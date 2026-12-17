# 102c: improve the congruent dodecahedron packing bound

Proposed bound:
`C_102c ≤ 0.974381684617*`.

The computed exact upper endpoint, before upward rounding, is
`34725121777208053698722384306773488983205468750 /
35638110121987832964145112269404789673678271443`.
This improves Xiang's exact upper endpoint by more than 0.000000438380.

## Proof overlay

Use the body `K = (501/500) D` and the normalized test function `f`
from Xiang's [spin-5 certificate](https://github.com/xccElephant/dodecahedron-packing-bounds/tree/8ee13e80c7379ed272e8237c00f8a4f1a500e9bd/proof_s28_s5).
Only the radial 6×6 part of the scalar block changes. The two other spin
blocks, the angular directions, and the packing-to-dilate transfer stay fixed.

Let `s = (7 |x| / 8)^2`. Subtract the nonnegative function
`δ exp(-s) q(s)^2` from `f(x,R)`, with `δ = 3/2000000` and

```text
q(s) = (1000000000000 - 311994982287 s - 53254561161 s²
        + 7058107246 s³ + 962332040 s⁴ - 59610952 s⁵) / 10^12.
```

To obtain this correction at the matrix level, use the six radial basis
vectors with powers 0 through 5. For powers `a,b`, the Gaussian factor
separates and the remaining radial polynomial is
`E[|t + U|^(2a) |t - U|^(2b)]`, where `|t|² = s` and `U` has independent
normal coordinates of variance 1/2. It is monic of degree `a+b`. For each
degree, fix all but one matrix entry from the rational seed and solve
in descending order to match the coefficients of `q²`. The final
matrix-polynomial identity is exact, including the factor 2 on symmetric
off-diagonal entries. To verify it, rotate `t` to the first coordinate
and expand `(s + |U|² ± 2 sqrt(s) U1)`; odd moments vanish, and for
nonnegative integers `m,k`,
`E[U1^(2m) |U|^(2k)] = (3/2)_(m+k) / (2m+1)` by averaging over
the uniform direction of `U`. This verifies the subtraction for all
translations and rotations, not just the sampled orientations.

Exact rational LDL checks show the three retained or corrected blocks are
strictly positive definite. Therefore the corrected function is of positive
type by the same Gram construction. Crucially, the correction is pointwise
nonnegative, so `f_new ≤ f` everywhere; all the old nonpositivity checks
for disjoint interiors continue to apply. The 282-million-node spatial
certificate is inherited, not rerun here. No new dilation or geometric
reduction is assumed.

In Xiang's normalization, `f_new(0,I) = f(0,I) − δ`, since `q(0)=1`.
The normalized scalar Fourier mass decreases by
`δ E[q(|U|²)^2]`. The checker computes this moment both from the square
and independently by integrating the individual matrix basis products:
if `t,U` are independent Gaussians with coordinate variance 1/2, then
`t+U` and `t−U` are independent with coordinate variance 1. The corrected
mass is strictly positive. Applying the same exact volume bound, Gaussian
normalization and factor `(501/500)^3` gives the endpoint above.

## Replay

Run `sh replay.sh` from a clean extraction (Python 3 standard library only).
The pinned MIT files provide Xiang's unchanged algebraic baseline checker;
the independent overlay checks the polynomial, two mass formulas, 28
positive pivots, and upward rounding. A negative control rejects twice the
chosen subtraction as non-PSD. It does not rerun Xiang's geometric sign
verification. No new Lean proof or outside replay is claimed.

Credit: Chucheng Xiang's [paper and certificate](https://doi.org/10.5281/zenodo.25117155),
and the Cohn–Elkies / de Oliveira Filho–Vallentin packing bounds used there.
The pinned Xiang files and their original MIT notice are under `upstream/`.
AI assisted with direction optimization, exact checking, and
replay packaging for NIGHTFALL.

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
