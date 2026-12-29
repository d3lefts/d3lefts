# Quantitative tensor determination: an asymmetric improvement of GLN’s near-Kronecker theorem

NIGHTFALL Research, 29 December 2026. Written mathematics and finite exact checks; not yet a Lean theorem or priority-certified global novelty claim.

**Result.** Under GLN’s `near_kronecker` hypotheses (index and dictionary sizes at most real m ≥ 2, integral dictionary entries bounded by m, characteristic-zero coefficient field K), write H_h(F,T) for the condition that every integer row annihilating F with sup norm ≤ h annihilates T. If D contains F⊗G, then

    H_(m^4)(F,T) and H_(m^10)(G,U) imply H_m(D,T⊗U).

The hypotheses may be interchanged. In particular the symmetric exponent **10** replaces GLN’s stated 70 and our earlier 15. This is an exact strengthening of the same quantified conclusion, not a claim to replace the planar separation or solve any further GLN headline theorem. It isolates a one-sided lattice approximation rather than approximating both tensor factors.

## 1. Projected-lattice determination

For S = span_R G, choose a primitive quotient B: Z^d → Z^r with kernel S∩Z^d and put P = B([-1,1]^d). For epsilon ≥ 0, the rational near-span is precisely B_Q^{-1}(span_Q(Z^r∩epsilon P)). The proof is the integral lift plus bounded real error argument in our GLN intake. This gives exact rank and separation certificates and a finite rational filtration. No priority claim to this standard lattice geometry is made.

If every real multiple of a rational vector u has sup-distance at most eta from S+Z^d, then u is in the rational near-span at epsilon = 2 eta. Indeed, cover a compact segment of the projected line by finitely many closed translates of eta P centered at lattice points. Their nonempty preimages on the segment have a connected intersection graph. Adjacent centers differ by an element of Z^r∩2eta P. Starting at the zero center gives an endpoint center in the span of these elements. Distance of the projected segment endpoint from that span is bounded independently of segment length; dividing by length and taking the limit establishes membership. Since all relevant vectors are rational, real and rational span membership agree. See the intake for the full argument.

## 2. A sharper Fourier estimate

Let S be the real span of an integral dictionary G and x∈R^d satisfy H_n(G,x), n a positive integer. Average K_n(s−x) = product_i |1+exp(2πi(s_i−x_i))|^(2n) over the compact rational subtorus S/(S∩Z^d), with normalized Haar measure. Its frequencies have sup norm at most n, coefficients are nonnegative, and Haar averaging deletes the frequencies not annihilating S. Every surviving phase equals 1 by H_n. The central coefficient gives a lower bound binom(2n,n)^d.

The elementary sharper estimate is

    binom(2n,n) / 4^n ≥ 1/(2 sqrt(n)).

It holds with equality at n=1 and inductively because the ratio of consecutive normalized central coefficients is (2n+1)/(2n+2) ≥ sqrt(n/(n+1)), by squaring. In the absence of eta approximation, at every s one coordinate has modular distance r > eta, 0 ≤ r ≤ 1/2. Integration of tan t ≥ t yields cos t ≤ exp(−t²/2) for 0 ≤ t < π/2, with the endpoint by continuity. Therefore that factor is at most 4^n exp(−π² eta² n) and the others at most 4^n. Contradiction follows whenever

    d log(2 sqrt(n)) < π² eta² n.

Thus every scalar multiple of every rational basis coordinate of U is eta-close modulo S+Z^d. The basis-coordinate reduction works for arbitrary characteristic-zero K: choose a Q-basis of the finite-dimensional Q-span of its finitely many coefficients; H_n holds coefficientwise, and multiplication of a real coordinate by any real scalar preserves its annihilation equations. Apply connected rounding at each coordinate.

Set M=m^4+1, epsilon=1/M, eta=epsilon/2, n=floor(m^10). Then n≥(1023/1024)m^10 and M≤(17/16)m^4. By π>3.14, the right side is strictly greater than (109/50)m², since (3.14²/4)(1023/1024)(256/289)>109/50. The left side is at most m(log2+5log m). For m≥2, use log2<0.694, log(7/3)<0.848, and concavity:

    log m ≤ log(7/3) + (3/7)(m−7/3).
    (109/50)m − log2 − 5log m
      > (109/50−15/7)m + 5−0.694−5(0.848) > 0.

The last expression increases with m and is already positive at 2. The log bounds follow from finite exponential Taylor sums. This proves U belongs to nearSpan_K(G,epsilon).

## 3. One-sided tensor determination

Let Λ be any integer array of sup norm at most m annihilating D. Regard Λ as a matrix with at most m rows and at most m columns. Center the integral generators z of nearSpan(G,epsilon) by subtracting rounded integer G-combinations: the resulting generators z (together with G itself) have a real approximant v∈span_R G with ||z−v||∞≤epsilon and ||v||∞≤m²/2. This follows by taking coefficients in [−1/2,1/2] after rounding; original dictionary elements satisfy the same bound because m≥2. The centered integral generators still span the same rational near-span.

For every f∈F, f^TΛv = 0, because Λ annihilates the dictionary tensors f⊗g. Hence

    |f^TΛz| = |f^TΛ(z−v)| ≤ m^4 epsilon < 1.

The left side is integral, so it is zero. Accordingly Λz is an integer functional annihilating F. Its coordinate norm is bounded by m²(m²/2 + epsilon) < m^4. The hypothesis H_(m^4)(F,T) now forces T^TΛz=0. Since U is a K-linear combination of these z, T^TΛU=0. This gives H_m(D,T⊗U). For the transposed direction interchange factors.

This argument has no dependence on a chosen presentation of K beyond its characteristic zero; the approximants are used only for the integral generators. Empty dictionaries and zero-dimensional quotient cases satisfy the same argument (if a near-span generator has distance tolerance <1 from zero, it is zero).

## 4. Consolidated meaning for determination and realization

- Exact observation: quotient projected lattice gives the obstruction and the precise first recovery radius for a given finite target.
- Certification: an integral annihilator is the negative witness; bounded approximate integer generators provide the positive witness. The above asymmetric tensor law is the cost/height transfer rule.
- Stable realization: on compact exteriors, continuous translated observation profiles with a known common zero subgroup admit a finite separating family with positive margin. Supremum or positive averaging cannot erase these certificates. GLN constructs continuity through uniform rank-neighborhood control; positivity by itself is insufficient.
- Arithmetic assembly: GLN’s proved construction of charge/cost/code/section models supplies a concrete route beyond finite obstruction. The transfer to NIGHTFALL’s clock model still requires a compatible realization map; no identification is inferred merely from shared terminology or GLN’s verified arithmetic endpoint.

## 5. Primary source and verification boundary

[GLN `near_kronecker`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/TensorProduct.lean), [Bohr transference](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/BohrTransference.lean); source-pinned original theorem exponent 70. The earlier NIGHTFALL projected-lattice, connected rounding and exponent-15 proof remains in the intake. MIT independently reports five of eight checks passed (three kernels including Lean paranoid, and con-leche comparison); comparator running as of the 15:31 UTC report, two con-ron capacity failures with no verdict. The challenge/config file hashes match our intake pin. The new asymmetric strengthening is a separate handwritten result not included in MIT’s replay or GLN’s formalization. Finite controls check algebra and numerical inequalities; the general proof is above.


## 29 December 18:46 UTC — end-to-end Lean proof completed

[Exact original matrix-shaped theorem, source and seven independent kernel replay receipts](Lean/CERTIFICATION.md) now certify both asymmetric heights m^4/m^10 and symmetric C=10, with **only** propext, Classical.choice, Quot.sound and no admitted proofs. The Lean proof uses the discrete rounding chain, centering successive lattice-lift differences instead of the compact connected-cover argument; it also establishes the arbitrary-field transfer without any bound on the first dictionary's cardinality. The earlier status statements in this note describe the written-proof stage before this certificate. The projected-lattice and physical-model comparisons remain separate.
