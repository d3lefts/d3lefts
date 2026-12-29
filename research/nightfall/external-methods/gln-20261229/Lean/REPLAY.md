# NIGHTFALL quantitative GLN tensor theorem — Lean sources

This folder contains a standalone adaptation of the GLN Fourier argument and
new asymmetric contraction/rounding proof. Its scope is GLN's near-Kronecker
theorem, not the whole GLN project or an arithmetic/physics closure. The
anonymous GLN upstream source was pinned at
`9924a353b78b2920c20fdf585ae0e302d6206451` (Apache-2.0), specifically
`GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/BohrTransference.lean`,
`TensorProduct.lean`, and `Ladders/Defs.lean`. The original theorem chose
symmetric exponent 70. Its matrix `Near`, `Bdd`, and `pair` definitions are
reproduced under distinct names in the adapter.

The proof route avoids any quotient-lattice topology or connected-cover
formalization: the sharper Fourier theorem gives approximate lattice points for
every scalar multiple. Small successive scalar steps produce lattice differences
within two rounding errors plus the step size of the dictionary span. Center
those differences by rounded dictionary coefficients, contract integrally into
bounded exact annihilators of the first dictionary, then use induction and the
Archimedean property. This proves the factor-two-with-margin assertion without
assuming the near-span conclusion. Rational basis coordinates then transfer the
real theorem to every characteristic-zero field.

Toolchain: Lean 4.34.0 commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`.
Mathlib 4.34.0 commit `5ed2965256430c3649e86755f9576b54eca72435`.
The local toolchain and Mathlib compiled cache were reused from the prior Uyar
replay. The original GLN repository used Lean 4.34.1; these sources are an
independent adaptation to 4.34.0, not a build or replay of the original GLN tree.

## Source compilation

Use a pinned Mathlib project with the toolchain above and all needed imports
built. From this directory set LEAN_PATH to the project's package oleans and
this directory. The script below assumes absolute paths.

```sh
# change this path to the local Mathlib project with its dependencies built:
BASE=/absolute/path/to/pinned/mathlib/project
export LEAN_PATH="$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)$BASE/.lake/build/lib/lean:$PWD"
export LEAN_NUM_THREADS=1
for mod in AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter; do
  lean -o "$mod.olean" "$mod.lean" > "$mod.replay.log" 2>&1 || exit
  if grep -E 'sorryAx|uses `sorry`|error:' "$mod.replay.log"; then exit 1; fi
done
```

The logs in this record are the actual local compiler receipts (not a claim that
Mathlib's imported dependencies were rebuilt from source). The matrix adapter
uses the real Matrix.Kronecker operator and exposes both asymmetric heights 4/10
and the symmetric exponent 10. Standard Lean mathematical axioms only at the
audited endpoints are required for certification; any error, placeholder proof,
or extra axiom invalidates this claim.

## Explicit endpoint audit

The local source compilation succeeded for all seven modules. The following
endpoints in particular report exactly `[propext, Classical.choice, Quot.sound]`:

- `Nightfall.GLN.tensor_asymmetric_reals`;
- `Nightfall.GLN.tensor_asymmetric_field` (with no first-dictionary size bound);
- `Nightfall.GLN.hull_tensor_asymmetric`;
- `Nightfall.GLN.nearMatrix_iff_hull`;
- `Nightfall.GLN.near_kronecker_asymmetric`;
- `Nightfall.GLN.near_kronecker_10`.

After compiling, replay the theorem declarations with the kernel checker:

```sh
for mod in AsymmetricContraction AsymmetricChain AsymmetricParameters SharpCos SharpBohr FullTransfer GLNMatrixAdapter; do
  leanchecker --verbose "$mod" || exit
done
```

The module-specific kernel replay receipts record execution against the pinned
Mathlib dependencies. No module adds an axiom, admits a theorem, or uses `sorry`.
