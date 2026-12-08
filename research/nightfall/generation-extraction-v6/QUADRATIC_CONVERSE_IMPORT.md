# §5.13: quadratic multiplicative converse import candidates

Immutable upstream source: [PaperLib e40841e338ca701766205118b02a9f4339ceef94](https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94).

1. `PaperLib.LinearAlgebra.Matrix.GrothendieckInequality` provides `gamma2Dual_le_krivineConst_mul_signBilinearNorm`, `krivineConst_lt_two`, and the sign-norm bounding interface. Its upstream dependencies include Cslib Frontier's Goemans–Williamson module and TauCeti's John ellipsoid through factorization norms.
2. `PaperLib.Optimization.Conic.Elliptope.NormalCone` provides elliptope compactness, unit-Gram representation, and `mem_convexNormalCone_elliptope_iff`. For a maximizing correlation matrix, the normal decomposition yields a diagonal majorant whose diagonal sum equals the objective value by complementary slackness. Do this for both signs and combine the two diagonals on a zero-diagonal homogeneous form. This avoids rewriting general Slater duality.
3. The local polarization module supplies the algebraic factor-two bridge from the box quadratic bound to a bilinear bound. Its scoped replay does not cover the analytic imports or realization of a unit-norm measurement.

The upstream uses Lean 4.36.0 final; this manuscript is locked to 4.36.0-rc2. The source has been located, not replayed on the manuscript pin. Do not change the pin, treat a source citation as a receipt, or count this module as §5.13 sign-off. Next: isolate the upstream dependency cone, check source compatibility, prove diagonal-sum-to-measurement and attach the existing paid coordinate transfer.

Dependency-cone checkpoint: the two candidates reach 14 PaperLib modules before external imports, and directly reference Cslib Frontier's Goemans–Williamson development plus 10 TauCeti modules. The normal-cone route also reaches unrelated variational-analysis and Euclidean-reach infrastructure; do not import that entire cone as an unreviewed pin change. Prefer the finite sign-factorization reduction to one diagonal and keep its normalization adapter independent of the source chosen for the analytic theorem.
