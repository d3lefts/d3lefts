#!/usr/bin/env bash
set -euo pipefail
ABC=$(cd "${1:?Usage: replay_capture.sh /path/to/abc-lean}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$ABC" rev-parse HEAD)" = 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
lean --version | grep -F 'version 4.36.0'
cd "$ABC"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC"/{FiniteClassification,ArithmeticHeightBridge,UniformCapture}.lean "$BUILD/"
cd "$BUILD"
export LEAN_PATH="$BUILD:$LEAN_PATH"
for f in FiniteClassification ArithmeticHeightBridge UniformCapture; do
  echo "Checking $f"
  lean -o "$f.olean" "$f.lean" | tee "$f.audit.log"
  if grep -q 'sorryAx\|declaration uses.*sorry' "$f.audit.log"; then exit 1; fi
done
python3 - <<'PY'
from pathlib import Path
import re
s=Path('UniformCapture.audit.log').read_text()
for name in ['binomialLocus_sound','uniform_grouping','uniform_binomial_capture',
            'unpowered_equations_periodic','numberField_torsion_power',
            'monomialValue_power','uniform_polynomial_capture']:
    matches=re.findall(r"'([^']*\."+name+r")' depends on axioms: \[([^\]]*)\]",s)
    assert len(matches)==1,(name,matches)
    assert set(x.strip() for x in matches[0][1].split(',')) <= {'propext','Classical.choice','Quot.sound'}, matches
print("PASS: uniform high-power finite binomial capture on fixed supports; standard axioms only")
PY
cat > Sanity.lean <<'LEAN'
import UniformCapture
open Nightfall.Flagship
example : ¬ binomialLocus ({1} : Finset ℚ)
    (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) (fun _ => 1) := by
  intro h
  have hc := binomialLocus_sound _ _ _ h (0 : Fin 1)
  norm_num at hc
LEAN
lean Sanity.lean
cat > FalseCapture.lean <<'LEAN'
import UniformCapture
open Nightfall.Flagship
example : binomialLocus ({1} : Finset ℚ)
    (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) (fun _ => 1) := by
  classical
  unfold binomialLocus retainedLabels
  simp
LEAN
if lean FalseCapture.lean > negative.log 2>&1; then
  echo "FAIL: accepted false constant-equation locus"; exit 1
fi
cat negative.log
grep -F 'error:' negative.log
echo "PASS: negative constant-equation control rejected"
