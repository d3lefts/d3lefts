#!/usr/bin/env bash
set -euo pipefail
ML=$(cd "${1:?Usage: replay.sh /absolute/path/to/mathlib}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
PIN=b19a33db3379b26e9dd8e640ee93c4f0548fca0a
test "$(git -C "$ML" rev-parse HEAD)" = "$PIN"
lean --version | grep -F 'version 4.37.0'
printf 'Mathlib %s (pinned official dependency cache permitted)\n' "$PIN"
ML_PATH=$(cd "$ML" && lake env printenv LEAN_PATH)
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC"/*.lean "$BUILD"/
cd "$BUILD"
export LEAN_PATH="$BUILD:$ML_PATH"
for f in ShiftedSeries ShiftedTail LocalResidue LogDerivTail ActualResidue PrimeDerivative \
    PrimePowerExpansion MobiusCancellation SourceIdentity ShiftedResidue ResidueClassification \
    LocalLogModel ShiftedLocalLift FinalLocal; do
  echo "Checking $f"
  lean -DwarningAsError=false -o "$f.olean" "$f.lean"
done
# Mutate the public residue statement, not its proof: the kernel must reject it.
python3 - <<'PY'
from pathlib import Path
p=Path('ShiftedResidue.lean').read_text()
old="(∑ m ∈ Finset.range N, scaledResidue (s+1) m) / (z-s) + G z :=\n  ⟨continuedNormalizedDerivative_eq_initial"
assert p.count(old)==1
Path('Mutated.lean').write_text(p.replace(old, "(1 + ∑ m ∈ Finset.range N, scaledResidue (s+1) m) / (z-s) + G z :=\n  ⟨continuedNormalizedDerivative_eq_initial"))
PY
if lean Mutated.lean > negative.log 2>&1; then
  echo 'FAIL: mutated residue accepted'
  exit 1
fi
grep -E 'Type mismatch|Application type mismatch' negative.log | head -1
echo 'PASS: fresh downstream build; changed residue rejected.'
