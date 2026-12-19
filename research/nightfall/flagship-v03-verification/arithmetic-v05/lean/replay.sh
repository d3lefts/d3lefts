#!/usr/bin/env bash
set -euo pipefail
ML=$(cd "${1:?Usage: replay.sh /absolute/path/to/mathlib}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
PIN=b19a33db3379b26e9dd8e640ee93c4f0548fca0a
test "$(git -C "$ML" rev-parse HEAD)" = "$PIN"
lean --version | grep -F 'version 4.37.0'
printf 'Mathlib %s (official pinned dependency cache)\n' "$PIN"
cd "$ML"
ML_PATH=$(lake env printenv LEAN_PATH)
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC"/*.lean "$BUILD"/
cd "$BUILD"
export LEAN_PATH="$BUILD:$ML_PATH"
for f in PrimeWitness DiagonalWitness DiagonalSearch IntegerMatrixTransport UnitTorusTransport SupportAssembly \
  TraceEnumeration CauchyTrace TraceGramInverse TraceRealization CertifiedRealization PolynomialSignatureBridge; do
  echo "Checking $f"
  lean -o "$f.olean" "$f.lean" | tee "$f.audit"
  if grep -E 'sorryAx|declaration uses.*sorry' "$f.audit"; then exit 1; fi
done
cat > Positive.lean <<'LEAN'
import CertifiedRealization
open Nightfall.FiniteClassification
example : checkDiagonalCert (0 : Matrix (Fin 1) (Fin 1) ℤ) 0 1 1 1 1 = true := by decide
LEAN
lean Positive.lean
cat > Negative.lean <<'LEAN'
import CertifiedRealization
open Nightfall.FiniteClassification
example : checkDiagonalCert (0 : Matrix (Fin 1) (Fin 1) ℤ) 1 1 1 1 1 = true := by decide
LEAN
if lean Negative.lean > negative.log 2>&1; then
  echo 'FAIL: false integer diagonal certificate accepted'
  exit 1
fi
grep -E 'error:.*decide' negative.log | head -1
python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext','Classical.choice','Quot.sound'}
seen=set()
for p in Path('.').glob('*.audit'):
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.read_text()):
        assert set(a.strip() for a in axioms.split(',') if a.strip()) <= allowed, name
        seen.add(name)
assert any(n.endswith('.certified_torus_trace_decision') for n in seen)
assert any(n.endswith('.certified_torus_trace_decision_from_original_rhs') for n in seen)
assert any(n.endswith('.powerBasis_traceRoots_complete') for n in seen)
assert any(n.endswith('.mem_traceTorsionFilter_iff') for n in seen)
assert any(n.endswith(".monomial_ratio_system_iff_laurent") for n in seen)
assert any(n.endswith(".certified_monomial_signature_decision") for n in seen)
assert any(n.endswith(".eventual_injectivity_residue") for n in seen)
print(f'PASS: {len(seen)} distinct declarations audited; standard axioms only; false certificate rejected.')
PY
