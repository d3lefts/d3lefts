#!/usr/bin/env bash
set -euo pipefail
# Lean 4.34.0, Mathlib pin 5ed2965256430c3649e86755f9576b54eca72435.
# Set MATHLIB_PROJECT to a Lake project with the exact dependency manifest in this directory.
# Its .lake/packages dependencies must already have been built (e.g. official Mathlib cache).
: "${MATHLIB_PROJECT:?set to compiled project with pinned Mathlib dependencies}"
MATHLIB_PROJECT=$(realpath "$MATHLIB_PROJECT")
HERE=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$HERE"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$HERE:$(printf '%s\n' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean | paste -sd:):$MATHLIB_PROJECT/.lake/build/lib/lean"
lean --version
for module in AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter; do
  lean -o "$module.olean" "$module.lean"
  printf 'BUILD %s EXIT 0\n' "$module"
done
for module in AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter; do
  leanchecker --verbose "$module"
  printf 'KERNEL REPLAY %s EXIT 0\n' "$module"
done
