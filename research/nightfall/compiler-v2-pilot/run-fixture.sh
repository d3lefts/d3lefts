#!/usr/bin/env bash
set -euo pipefail
# This runner is deliberately restricted to the isolated no-Mathlib fixture.
[[ "${GITHUB_ACTIONS:-}" == true && "${RUNNER_ENVIRONMENT:-}" == github-hosted ]] || {
  echo "Use a disposable GitHub-hosted runner; no local compiler installation." >&2; exit 2;
}
[[ "$(uname -s)-$(uname -m)" == Linux-x86_64 ]]
src="$(cd "$(dirname "$0")" && pwd)"
out="$(realpath -m "${1:?evidence output directory required}")"
mkdir -p "$out"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 "$src/fingerprint.py" "$src" > "$out/inputs.json"
git -C "$src" rev-parse HEAD > "$out/commit.txt"
printf '%s\n' "${GITHUB_RUN_ID:?}" "${GITHUB_RUN_ATTEMPT:?}" > "$out/run.txt"
readarray -t lock < <(python3 - "$src/release-lock.json" <<'PY'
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
export PATH="$work/toolchain/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee "$out/lean-version.txt"
grep -F "${lock[2]}" "$out/lean-version.txt"
lake --version | tee "$out/lake-version.txt"
command -v bwrap > "$out/sandbox.txt"
cp -a "$src/fixture" "$work/project"
cd "$work/project"

config() {
  python3 - "$1" <<'PY'
import json,sys
with open("comparator.json","w") as f:
    json.dump({"challenge_module":"Challenge","solution_module":sys.argv[1],
      "theorem_names":["Pilot.endpoint"],"definition_names":[],
      "permitted_axioms":["Classical.choice","Quot.sound","propext"]},f)
PY
  cp comparator.json "$out/$1-config.json"
}
# All semantic controls must be well-formed Lean declarations before comparison.
for m in Solution WrongStatement ForbiddenAxiom MissingProof; do
  lake build "$m" > "$out/$m-build.log" 2>&1
done
config Solution
/usr/bin/time -p lake comparator --paranoid 2>&1 | tee "$out/Solution-compare.log"
printf 'Solution\t0\n' > "$out/status.tsv"
for m in WrongStatement ForbiddenAxiom MissingProof BrokenProof; do
  config "$m"
  set +e
  /usr/bin/time -p lake comparator --paranoid > "$out/$m-compare.log" 2>&1
  rc=$?
  set -e
  printf '%s\t%s\n' "$m" "$rc" >> "$out/status.tsv"
  [[ "$rc" == 1 ]] || { echo "Unexpected exit code for $m: $rc"; exit 1; }
done
# Exact version-specific diagnostic assertions are to be established from
# the first hosted run; exit codes alone do not qualify this as accepted.
echo "Controls returned expected codes; inspect diagnostics and independent checker logs before acceptance."
