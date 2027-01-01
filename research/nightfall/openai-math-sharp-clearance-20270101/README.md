# Sharp clearance for finite noisy spectral recovery

Devin J. Wright · NIGHTFALL Research · AI-assisted working note · 1 January 2027 UTC

## Result

Consider the regularized determinant

    D(z) = ∏ⱼ (1 − zλⱼ) exp(zλⱼ),     ∑ⱼ |λⱼ|² ≤ B.

Suppose R and δ are positive, |z| ≤ R and |z − 1/λⱼ| ≥ δ for every nonzero multiplier. Set

    a = δ/(R+δ),       C(a) = (a − 1 − log a)/(1 − a)².

Then

    |D(z)| ≥ exp(−C(a) B R²).

The coefficient C(a) is best possible for a bound of this form uniform in B. Take one real multiplier λ = 1/(R+δ), z = R, and B = λ². Every inequality is then an equality. This does not assert the best bound for every independently prescribed energy B. The new exponent grows logarithmically with R/δ as δ decreases.

## Proof

Let w = zλ and t = |1−w|. The clearance condition gives t ≥ δ|λ|, and the triangle inequality gives 1 ≤ t + R|λ|. Hence t ≥ a. At λ = 0 the factor is one.

For t > 0 the identity

    t − 1 − log t = (t−1)² ∫₀¹ x/(1+(t−1)x) dx

shows that the coefficient on the right decreases with t. For t ≥ a it is at most C(a). This is a special case of sharp quadratic Taylor enclosures. The Lean proof compares derivatives along two line segments and needs no integration.

The identity 2 Re w = 1 + |w|² − t² gives

    log |(1−w) exp(w)| = log t + 1 − t + (|w|² − (t−1)²)/2
                       ≥ − C(a) |w|²,

using |t−1| ≤ |w|. Multiply finite bounds and pass to the product limit. For square-summable multipliers the ordinary analytic justification of product convergence is local uniform summability of the deviations of the tail factors from one, since each deviation is O(|zλ|²). The formal infinite theorem takes the product limit as a hypothesis.

## Consequence for Paper IV

[OpenAI, Paper IV §19.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.pdf) identifies spectral data from exact infinite cyclic intersections and specifies the missing finite stability estimate. [Blake Stone](https://github.com/blakestone-x/math/blob/8d6bdecd3759da0dd85335ed374fc98fdb650e54/Mathematical-Physics/OpenAI-ArithmeticTensorCurve-FiniteNoisyCyclicIntersections-StableSpectralMultisetRecovery-20261231/paper.md) supplied the conditional finite noisy construction. We retain his polynomial and replace his equation (5) by the floor above.

For power sums with errors εₙ, n = 2,…,M, write E = ∑ εₙ Rⁿ/n. The polynomial is the degree-M truncation of exp(−∑ b̂ₙ zⁿ/n). NIGHTFALL v6 bounds its uniform error by

    U = exp(Bs²/2) (exp(E)−1)/(1−R/s)
        + exp(Br²/2) (R/r)^(M+1)/(1−R/r),      s,r > R.

Indeed |D(z)| ≤ exp(B|z|²/2). Cauchy bounds its coefficient prefix at s and its tail independently at r. The perturbed log through degree M contributes an exponential minus one of weighted coefficient mass at most exp(E)−1. Multiplying this perturbation by the true prefix gives the first term, and the true tail gives the second. Only the formal power series coefficients through M enter the perturbation identity.

When U is below the new floor, the strict pointwise inequality |P−D| < |D| holds. Applied throughout a cleared contour, the usual Rouché theorem then gives equal zero counts with multiplicity. A contour must actually have the claimed clearance. No resolution of indistinguishable nearby roots is implied.

## Reproducible comparison

Use B = 1, R = 2, δ = 1/64. The floor exceeds Stone's by a factor greater than 2^122. The ratios below are rounded upward. The checks use rational Taylor bounds, including exp(4.86) > 129.

| Certificate | Moments 2 through M | Count | Uniform error allowed | Upper bound on U/floor |
|---|---:|---:|---:|---:|
| v6 example with Stone's floor | 94 | 93 | 2^−242 | 0.523 |
| New floor, s=7/3 and r=28/5 | 30 | 29 | 2^−60 | 0.966417 |
| New floor, s=7/3 and r=57/10 | 31 | 30 | 2^−58 | 0.679091 |

These are sufficient choices for the same input bounds. They are neither dataset measurements nor minimum sample counts. The v6 example is reproduced in the companion review archive. The new rows are reproduced by clearance_check.py.

## Formal scope and credit

The four-module patch contains the three necessary v6 spectral modules and SharpClearance.lean. The first module imports Mathlib directly to avoid pulling in the valuation library. There are 20 audited theorem endpoints in this standalone tree, nine introduced by this refinement. The endpoints clearance_limit, attained, and strict_margin prove the product floor, sharp example, and comparison under the explicit convergence, coefficient and convolution assumptions. Analytic construction of the determinant, trace-to-coefficient correspondence, and contour zero counting remain written arguments. No unconditional arithmetic or RH claim is made.

[Streeter and Dillon, Theorem 1](https://arxiv.org/abs/2308.00679) covers the real Taylor inequality. [Gil’, Theorem 2.1](https://emis.de/ft/14157) gives a lower bound via a path from zero to one and the minimum factor modulus along that path. The present comparison uses pointwise distance to reciprocal zeros. Priority for this precise constant and application has not been settled.

## Replay

Use Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52, compiled Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and its dependencies on LEAN_PATH. After checking SHA256SUMS, run bash run.sh, then LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean and python3 clearance_check.py. The prebuilt logs are log, audit.log and benchmark.log. One inherited unused-variable warning is recorded. The patch is for the openai/math repository root, in a clean checkout without NIGHTFALL changes.
