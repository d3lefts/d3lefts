#!/usr/bin/env bash
set -euo pipefail
ABC=$(cd "${1:?Usage: replay_e2e.sh /path/to/abc-lean}" && pwd)
SRC=$(cd "$(dirname "$0")" && pwd)
test "$(git -C "$ABC" rev-parse HEAD)" = 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
lean --version | grep -F 'version 4.36.0'
cd "$ABC"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
cp "$SRC"/*.lean "$BUILD/"
cd "$BUILD"
export LEAN_PATH="$BUILD:$LEAN_PATH"
# Compile independent branches even when one fails, to surface all available
# diagnostics. The final endpoint must compile and pass the axiom audit.
status=0
for f in FiniteClassification ArithmeticHeightBridge UniformCapture AffineCapture \
  TraceEnumeration CauchyTrace TraceGramInverse PrimeWitness DiagonalWitness \
  DiagonalSearch IntegerMatrixTransport UnitTorusTransport TraceRealization \
  CertifiedRealization SupportAssembly PolynomialSignatureBridge EffectiveThreshold \
  PowerBasisDiscriminant SplitCosets PolynomialInput AffineCosets CosetConsequences \
  PowerCollisionDichotomy FrozenCollisionEndpoint \
  PoweredDensity PoweredCosets SplitCosetClosure FrozenClosureEndpoint \
  IntegerDiagonalExistence IntegerDiagonalSearch ExactCosetAssembly ComputableCosetCatalogue \
  PresentedRootTable PresentedGram PresentedBinomial RetainedLabelCatalogue ExecutableCatalogue ExecutableSupport \
  ClosedBinomialLocus ExecutableAffineEndpoint \
  ExecutableTorsionOrder CatalogueSoundness SplitChartMembership GeometricCoverageEndpoint \
  FrozenFlagship; do
  echo "Checking $f"
  if ! lean -o "$f.olean" "$f.lean" 2>&1 | tee "$f.audit.log"; then
    status=1
  fi
  if grep -q 'sorryAx\|declaration uses.*sorry' "$f.audit.log"; then status=1; fi
done
test "$status" = 0
python3 - <<'PY'
from pathlib import Path
import re
targets = {
    'EffectiveThreshold': ['computed_affine_capture'],
    'PowerBasisDiscriminant': ['computed_discr_bound'],
    'SplitCosets': ['binomial_split_coset_classification'],
    'PolynomialInput': ['eval_systemTerms','computedRootTable_eq_rootTable','affine_system_computed_roots_capture'],
    'AffineCosets': ['affine_polynomial_split_coset_capture'],
    'PowerCollisionDichotomy': ['numberField_polynomial_collision_dichotomy'],
    'SplitCosetClosure': ['SplitCoset.supported_powered_affineClosure', 'affineClosure_finite_family'],
    'ExecutableCatalogue': ['mem_presentationRoots','executableTorusCatalogue_exact','binomialLocus_reindex'],
    'ClosedBinomialLocus': ['rational_split_chart_subset'],
    'ExecutableTorsionOrder': ['presentationRoots_card'],
    'CatalogueSoundness': ['executable_supported_phase_ne_zero'],
    'SplitChartMembership': ['holds_iff_chart'],
    'FrozenFlagship': ['frozen_flagship'],
    'GeometricCoverageEndpoint': ['executable_catalogue_exact_torsion_locus'],
    'ExecutableAffineEndpoint': ['executable_affine_all_inputs', 'executable_arbitrary_affine'],
    'ExecutableSupport': ['executableSupportedCatalogue_exact'],
    'FrozenClosureEndpoint': ['presented_affine_poweredClosure'],
    'FrozenCollisionEndpoint': ['polynomial_injectivity_dichotomy'],
    'CosetConsequences': ['affine_polynomial_all_inputs', 'affine_polynomial_finite_alphabet', 'affine_polynomial_unpowered_periodic'],
}
allowed = {'propext','Classical.choice','Quot.sound'}
for f,names in targets.items():
    s = Path(f+'.audit.log').read_text()
    for name in names:
        m = re.findall(r"'([^']*\."+name+r")' depends on axioms: \[([^\]]*)\]",s)
        assert len(m)==1,(name,m)
        assert {a.strip() for a in m[0][1].split(',') if a.strip()} <= allowed,(name,m)
        print('PASS axiom audit:',m[0])
PY
cat > Negative.lean <<'LEAN'
import AffineCosets
open Nightfall.Flagship
example : binomialLocus ({1} : Finset ℚ)
    (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℚ)) (fun _ => 1) := by
  classical
  unfold binomialLocus retainedLabels
  simp
LEAN
if lean Negative.lean >negative.log 2>&1; then
  echo "FAIL: accepted false constant-equation locus"; exit 1
fi
cat negative.log
grep -F 'error:' negative.log
echo "PASS: rational-point capture endpoint and negative control"
