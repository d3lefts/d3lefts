#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && "${RUNNER_ENVIRONMENT:-}" == github-hosted ]]
[[ "$(uname -s)-$(uname -m)" == Linux-x86_64 ]]
src="$(cd "$(dirname "$0")" && pwd)"
pilot="$(dirname "$src")/compiler-v2-pilot"
out="$(realpath -m "${1:?evidence directory required}")"
mkdir -p "$out"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
git -C "$src" rev-parse HEAD > "$out/commit.txt"
printf '%s\n' "${GITHUB_RUN_ID:?}" "${GITHUB_RUN_ATTEMPT:?}" > "$out/run.txt"
python3 "$pilot/fingerprint.py" "$src" > "$out/inputs.json"
sha256sum "$pilot/release-lock.json" "$pilot/fingerprint.py" > "$out/shared-inputs.txt"
{ nproc; free -m; df -h "$work"; uname -a; } > "$out/runner.txt"
bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev --die-with-parent --new-session -- /bin/true
readarray -t lock < <(python3 - "$pilot/release-lock.json" <<'PY'
import json,sys
d=json.load(open(sys.argv[1]))
print(d["url"])
print(d["sha256"])
print(d["lean_source_commit"])
PY
)
curl --fail --location --retry 3 --output "$work/lean.tar.zst" "${lock[0]}"
printf '%s  %s\n' "${lock[1]}" "$work/lean.tar.zst" | sha256sum -c
mkdir "$work/toolchain"
tar --zstd -xf "$work/lean.tar.zst" -C "$work/toolchain" --strip-components=1
export PATH="$work/toolchain/bin:$PATH" LEAN_NUM_THREADS=1 MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version | tee "$out/lean-version.txt"
grep -F "${lock[2]}" "$out/lean-version.txt"
lake --version | tee "$out/lake-version.txt"
cp -a "$src/fixture" "$work/project"
cd "$work/project"
cp lake-manifest.json "$work/manifest.expected"
measure() {
  local name="$1"; shift
  /usr/bin/time -v -o "$out/$name.time" "$@" 2>&1 | tee "$out/$name.log"
}
measure resolve timeout 300 lake resolve-deps
cmp lake-manifest.json "$work/manifest.expected"
python3 "$src/verify-deps.py" | tee "$out/dependencies.txt"
measure selective-cache timeout 600 lake exe cache get Mathlib.Basic.Real.Basic
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Basic/Real/Basic.olean
python3 "$src/verify-deps.py" > "$out/dependencies-after-cache.txt"
cmp lake-manifest.json "$work/manifest.expected"
measure cold timeout 180 lake build Solution
measure warm timeout 60 lake build Solution
cp PilotCore.lean "$work/core.original"
python3 - <<'PY'
from pathlib import Path
p=Path("PilotCore.lean")
s=p.read_text()
s=s.replace(" : 0 ≤ a * b :=\n  mul_nonneg ha hb"," : True := True.intro")
assert " : True := True.intro" in s
p.write_text(s)
PY
# Dependency change must cause a real endpoint elaboration failure, not a timeout.
set +e
measure stale-control timeout 90 lake build Solution
rc=$?
set -e
[[ "$rc" == 1 ]]
grep -E 'error: Solution\.lean:[0-9]+:[0-9]+:' "$out/stale-control.log"
cp "$work/core.original" PilotCore.lean
cmp PilotCore.lean "$src/fixture/PilotCore.lean"
measure restored timeout 180 lake build Solution
measure baseline-kernel timeout 180 lake env leanchecker -v Solution
measure paranoid timeout 900 lake comparator --paranoid
grep -F "Your solution is okay!" "$out/paranoid.log"
for kernel in "Lean paranoid" lean4lean nanoda con-leche con-ron "Lean default"; do
  grep -F "$kernel kernel accepts the solution" "$out/paranoid.log"
done
cmp lake-manifest.json "$work/manifest.expected"
python3 "$src/verify-deps.py" > "$out/dependencies-final.txt"
echo "Mathlib fixture, dependency invalidation and all six checker modes passed"
