# Peter Richtárik — Convex Optimization and the Riemann Hypothesis
External research intake · 2026-12-26 Central · Peter Richtárik (KAUST), preliminary v0.36a dated 26 December 2026

[Author-hosted PDF](https://richtarik.org/papers/Convex-Optimization-and-the-Riemann-Hypothesis.pdf), independently retrieved: 427 PDF pages, 4,460,843 bytes, SHA-256 `8ea820e411f8cc986c6f140355d3258b10efc084a3f01e281d3114e4f5a727e0`. The author identifies the work as AI-generated and undergoing verification, explicitly not a proof of RH. This intake examines the principal stated theorems, finite algebra, and source-evidence boundaries; it is not a 427-page independent proof audit.

## Main mathematical spine

- Equations (2.1.1–3) define A=Uᵀ with A_ij=floor(j/i), w_i=N+1−i, quadratic objective ||Ay−w||²/2, zero start and h=1/(2N³). The reported Theorem 2.1.1 characterizes RH by vanishing normalized residual at N² steps; subject to RH any superlinear step count suffices, while an off-line zero with real part β>1/2 obstructs budgets O(N^(3/2+β)). At N³ the residual vanishes without RH. The exact intermediate critical exponent remains open in general.
- Theorems 2.5.1/2.5.7 and the intervening corollaries relate relaxed randomized row projection to the deterministic residual: same expected iterate, distinct first/second-moment asymptotics. Chapter 3, Theorem 3.1.1 uses a projected oscillating target to extract zeta values and zero multiplicity from a scaled residual.
- Chapters 4–7 and Appendix B formulate curvature, finite LP, spectral covariance, sparse certificate and prime-counting criteria. For example, the reported Theorem 5.1.1 gives logarithmic growth exponent Θ−1/2 for maximum covariance eigenvalue divided by average variance, where Θ is the supremal real part of a nontrivial zero. Appendix C, Theorem C.1.1 explicitly takes tensor-geometry inputs in C.1.3 as hypotheses; it does not independently prove those imported results.

The analytic bridge in Chapter 2 uses cancellation in the floor kernel, a Mellin relation, and the Nyman–Beurling approximation criterion. A putative zero furnishes a direction strongly coupled to the target but weakly visible through the operator. This is an algorithm-budget obstruction, not finite-system nonexistence.

## Independently checked finite algebra

Define D_ik=1 if i divides k and 0 otherwise, and H_kj=1 if k≤j and 0 otherwise. Then A=DH since the product counts multiples of i up to j. The inverse of D has entries μ(k/i) on divisibility pairs and zero elsewhere; the inverse of H is the forward adjacent-difference matrix. Thus A is unimodular and y=H⁻¹D⁻¹w exactly solves the finite system, with no zeta-zero assumption. In particular strong convexity follows from invertibility, although its modulus may depend sharply on N.

For gradient residual r=w−Ay, B=AAᵀ and r'=(I−hB)r. Sample row i with probability B_ii/S, where S=tr B; a relaxed Kaczmarz step of factor α=hS updates r by subtracting α B[:,i] r_i/B_ii. The conditional average equals (I−hB)r by summing the row probabilities, and the repeated deterministic residual is consequently the mean stochastic residual. Equality of expected iterates does not imply equality of mean norms or squared norms.

Independent standard-library exact replay (source [check](check_richtarik_finite.py)): matrices N=1..64, 89,440 matrix-entry positions checked across the identities above, integer exact solutions reconstructed; 60 exact rational one-/two-step expectation identities for N=1..10. The author’s analytic convergence, asymptotic-rate, zero-multiplicity and LP criteria have NOT been independently proved by this finite replay.

## NIGHTFALL relevance

The useful transfer is **exact determination versus the resource cost of realizing it**. In this example the observation/linear system is already injective, and direct substitution solves every finite problem exactly. The question instead is whether a prescribed iterative observation/solver interface can recover the target with a growing restricted budget, and the rate detects analytic structure. This fits the distinct quotient, observable-span, resource and certificate layers of [the unification checkpoint](../FLAGSHIP_UNIFICATION_20261223.md); a finite invertibility proof, spectral obstruction to a specified method, asymptotic complexity class and lower certificate are different assertions. The same distinction motivates our own optimization work: a dual lower bound does not construct a cheap feasible solution, and a convergence barrier for gradient descent does not establish a barrier for all algorithms.

The domain-specific near-null witness is the most important lead for our structural recoverability theory: in a family of operators, quantify target alignment against the singular directions accessible under a prescribed iteration polynomial and budget. Establish any cross-domain transfer as a theorem with fixed interfaces, comparison costs, and independent proof, not an analogy between RH and general determination.

No third-party PDF, source prose, or proof corpus copied into the repo. No change to the status of RH, publication claims, proof passports, or NIGHTFALL originality.
