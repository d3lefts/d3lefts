# Changes in the integrated circulation draft

The 41-page v0.3.1 manuscript and the 16-page working note are consolidated into a 43-page manuscript. Both predecessor texts are preserved separately. There is no second paper required for any of the overlap proofs.

| Claim | Location | Logical change |
|---|---|---|
| Price of a positive label | Proposition 2.1 | Pruning constant subtrees makes the maximal charge on all paths equal to the optimal accepting charge. A finite binary menu then costs exactly this much to optimize. |
| Connectivity | Lemma 6.1 and equation (8) | One filtration controls all homological degrees needed for affine tests, and simple connectivity when at least three dimensions remain. The complex polynomial argument supplies the homological part. |
| Arbitrary quotas | Theorem 6.5 | A direct split of the Koszul strand computes each multigraded Betti number of the dual ideal, including multiplicities. Its regularity recovers the preceding dimension formula. |
| Scan and equality tests | Corollary 6.6 and Theorem 6.7 | The first criterion compares two bounds. The second uses connectivity and three precise conditions for hitting the cost T−2. With nontrivial fundamental group the adaptive costs equal T−2. In that class the uniform-quota gap is unbounded exactly for complexes acyclic over all fields. |
| Equality at width | Theorem 6.8 and Corollary 6.9 | For equal-weight alternatives, attaining width in even one of the four adaptive tasks is equivalent to vertex decomposability of the expanded complex. It forces all four costs and the maximum over fields to equal the width. |
| Low-dimensional classification | Theorem 6.10 | In the unit-quota case the support complex may be nonpure and have absent coordinates. Through dimension two the table gives all four costs and characterizes every failure of the proposed three-way equality. |
| Fixed family | Theorem 6.11 | Complements of 135 triangles on 52 vertices give a gap exactly equal to the smallest quota, for every positive quota vector. The eight-coordinate example already gives a gap of one at unit quotas. |
| Coverage | Theorem 8.1 | Finite infeasibility witnesses and the coloring characterization apply to every real profile family, with infima for noncompact sets. Sound verifier acceptance is separate. |
| Curvature | Theorem 9.2 | The former Proposition 9.3 is absorbed into a single smoothing argument. Compactness of the projections retains the nonnegative subspace inside the common kernel. The general multiplier theorem is no longer a premise of this proof. |
| Rational recovery | Theorem 11.1 and Corollary 11.2 | Optimizing the stated lifting factor reduces to adjacent integers. A sharp coordinatewise rounding constant yields a multiplicative interval. Aggregation of every band works in every dimension and order considered. |

## Precise limits

The universal equality in the question fails for affine queries. The examples leave recognition and optimization equal. They do not decide whether the latter can cost strictly more for the minimum-of-maxima problem with nonunit quotas. The low-dimensional classification concerns the original support complex with unit quotas, before raising the block lengths by the tolerance. It does not extend to every complex with larger faces.

The fixed example only needs a nonidentity permutation image. No isomorphism type of its fundamental group is asserted. The sharp rounding factor refers to coordinatewise domination on the simplex. An individual objective may have a better ratio.

## Review targets

- In Proposition 2.1 check pruning with unreachable nodes, a zero budget and a zero locus covered by several affine labels.
- In Lemma 6.1 verify both overlap inclusions and the positive-dimensional intersection convention. In Theorem 6.5 check the empty wedge, degrees missing quota, the degree shift for the ideal and independence of the input field.
- In Theorems 6.7 and 6.8 test late failure, mandatory coordinates, simultaneous deletion, preservation of links and the rank drop under restriction. Check the growth criterion first on a circle and then on the two-disk example.
- In Theorem 9.2 verify that the limiting projection annihilates the gradient differences before invoking stationarity. In Corollary 11.2 check every coordinate of the extremal vector and the denominator of a refined band.
- Audit external citations and priority separately before publication. The earlier referee reports predate these arguments.
