#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
ABC="$(cd "$1" && pwd)"
EFSCDIR="$(cd "$2" && pwd)"
test "$(git -C "$ABC" rev-parse HEAD)" = 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
test "$(git -C "$ABC/.lake/packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT
CORE="$(cd "$ROOT" && lake env printenv LEAN_PATH)"
UPSTREAM="$(cd "$ABC" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$BUILD:$ROOT/.lake/build/lib/lean:$UPSTREAM:$CORE"
cp "$EFSCDIR"/*.lean "$BUILD/"
cp "$ROOT/ArithmeticExtraction.lean" "$BUILD/"
cd "$BUILD"
for f in FiniteClassification ArithmeticHeightBridge UniformCapture AffineCapture \
  TraceEnumeration CauchyTrace TraceGramInverse PrimeWitness DiagonalWitness \
  DiagonalSearch IntegerMatrixTransport UnitTorusTransport TraceRealization \
  CertifiedRealization SupportAssembly PolynomialSignatureBridge EffectiveThreshold \
  PowerBasisDiscriminant SplitCosets PolynomialInput AffineCosets CosetConsequences \
  PowerCollisionDichotomy FrozenCollisionEndpoint PoweredDensity PoweredCosets \
  SplitCosetClosure FrozenClosureEndpoint IntegerDiagonalExistence IntegerDiagonalSearch \
  ExactCosetAssembly ComputableCosetCatalogue PresentedRootTable PresentedGram \
  PresentedBinomial RetainedLabelCatalogue ExecutableCatalogue ExecutableSupport \
  ClosedBinomialLocus ExecutableAffineEndpoint ExecutableTorsionOrder CatalogueSoundness \
  SplitChartMembership GeometricCoverageEndpoint FrozenFlagship; do
  echo "CHECK EFSC $f"
  lean -o "$f.olean" "$f.lean"
done
lean ArithmeticExtraction.lean | tee new-endpoint.log
python3 - <<'PY'
import re
from pathlib import Path
s=Path('new-endpoint.log').read_text()
for name in ['efsc_parameter_extraction','efsc_parameter_extraction_real','efsc_parameter_extraction_checked']:
    m=re.search(r"'Nightfall.Recoverability."+name+r"' depends on axioms: \[([^\]]*)\]",s,re.S)
    assert m and {x.strip() for x in m[1].split(',')} <= {'propext','Classical.choice','Quot.sound'}, name
    print('PASS arithmetic endpoint axiom audit:',name)
PY
