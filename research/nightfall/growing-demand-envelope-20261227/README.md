# Two-candidate exact proof-size envelope

December 27, 2026. Proof-preserving compression for *The Cost of Determination* v3 (137 pages, 20:40 UTC saved PDF), Theorems 3.4–3.6 and Corollary 3.7, pp. 16–19. The original manuscript was read on these pages; no author source alteration or publication is made.

Let v=N−q+1, P=q+d and M=min(floor(v/2), v−d−1). In the admissible domain 0≤M≤floor(v/2), define k=floor(M/P), J=ceil(M/P). The envelope in (3.6) simplifies exactly to

    U(v,q,d) = max{ binom(v,kP)/(k+1), binom(v,M)/(J+1) }.

Proof: for 0≤a≤floor(v/2), binom(v,a)/(a+1) is nondecreasing, as its successive ratio is (v−a)/(a+2). For jP≤M multiply this by the nondecreasing (jP+1)/(j+1), so binom(v,jP)/(j+1) is nondecreasing up to k. For j≥J the numerator is capped and the denominator strictly grows. If M is divisible by P the two candidates coincide; M=0 gives U=1. For P>1 the uncapped sequence is strictly increasing. This is an exact finite evaluation of the **envelope**, not an exact finite formula for the original extremal ratio RN(d). Theorem 3.6 supplies the asymptotic equivalence under its existing assumptions.

## Consolidation

Use this identity in (3.6) to express the optimization in two integers. The square-root transition of Corollary 3.7 follows by evaluating the binomial ratio at these two candidates: for fixed transition index K≥1 and d=v/(2K)+z sqrt(v)+o(sqrt(v)), away from the centre by s sqrt(v)+o(sqrt(v)), the layer ratio tends to exp(−2s²). The K+1-row choice has the extra left shortfall K z_− sqrt(v), and in the K=1 case the common feasibility loss on the right is z_+ sqrt(v); the K+2-row choice reaches M when competitive. Thus the existing formula (3.7), the strict proof-size conclusion on either side of the tie, and both constructions at equality remain. Away from integer transitions the linear-demand regimes in Theorem 3.4(ii) follow immediately from the two-candidate envelope and Theorem 3.6, so can be stated once. Preserve the finite two-sided bound (3.4), the sublinear slice and uniformity proof (used by Theorem 3.6), universal cap plus eventual exact two-row conclusion, Proposition 3.5, central-layer ratio estimate, and fixed-demand stability. These are distinct results. Do not remove the asymptotic-equivalence proof. If space is constrained, the duplicated transition plot/caption and repeated exposition are lower-priority than the equation and strict proof-size conclusion.

The analytic nineteen-proof count and early field transfer are already in v3, pp. 4–5; no duplication. The threshold example at [the field-bundling companion](../coverage-rank-bundling-20261227/README.md) may replace the value-only warning on p. 68 in the same volume.

Exact independent integer controls [check.js](check.js) compare the two-candidate value to the maximization over all j up to J, for 335,327 triples 2≤v≤125, 1≤P≤v, 0≤M≤floor(v/2). All passed, including 22,976 coincident candidates and 42 distinct candidate ties. The elementary monotonicity proof, rather than finite checks, establishes the identity generally. No new worldwide-priority or human-review claim.
