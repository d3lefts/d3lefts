#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
d=OAI/AlgebraicGeometry/Langlands/EtaleTheory/Riemann
for f in SpectralCoefficientBudget SpectralDeterminantGrowth SpectralOptimizedBound SharpClearance;do
 lean -o $d/$f.olean $d/$f.lean
 leanchecker "${d//\//.}.$f"
 echo "$f build and replay PASS"
done
