#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_ACTIONS:-}" == true && "${RUNNER_ENVIRONMENT:-}" == github-hosted ]]
[[ "$(uname -s)-$(uname -m)" == Linux-x86_64 ]]
src="$(cd "$(dirname "$0")" && pwd)"
pilot="$src"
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
cp -a "$src/project" "$work/project"
cd "$work/project"
cp lake-manifest.json "$work/manifest.expected"
measure() {
  local name="$1"; shift
  /usr/bin/time -v -o "$out/$name.time" "$@" 2>&1 | tee "$out/$name.log"
}
measure resolve timeout 300 lake resolve-deps
cmp lake-manifest.json "$work/manifest.expected"
python3 "$src/verify-deps.py" | tee "$out/dependencies.txt"
measure selective-cache timeout 900 lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal Mathlib.Algebra.Polynomial.Derivative Mathlib.Algebra.Polynomial.Degree.Lemmas Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.BigOperators Mathlib.RingTheory.PowerSeries.Log Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.Powerset Mathlib.Algebra.Module.LinearMap.Basic Mathlib.Tactic
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean
python3 "$src/verify-deps.py" > "$out/dependencies-after-cache.txt"
cmp lake-manifest.json "$work/manifest.expected"
measure cold timeout 900 lake build Solution
measure warm timeout 60 lake build Solution
measure standard timeout 600 lake env leanchecker -v Solution
measure paranoid timeout 1800 lake comparator --paranoid
grep -F "Your solution is okay!" "$out/paranoid.log"
for kernel in "Lean paranoid" lean4lean nanoda con-leche con-ron "Lean default"; do
  grep -F "$kernel kernel accepts the solution" "$out/paranoid.log"
done
cmp lake-manifest.json "$work/manifest.expected"
python3 "$src/verify-deps.py" > "$out/dependencies-final.txt"
echo "Actual signed cube block-sum endpoints accepted (NOT full manuscript certification)"
