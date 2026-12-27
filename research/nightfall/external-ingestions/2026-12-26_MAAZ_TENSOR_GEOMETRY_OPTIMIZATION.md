# Muhammad Maaz — An optimization view on tensor geometry
External research intake · 2026-12-26 (Central) · author: Muhammad Maaz · explanatory article, not a NIGHTFALL original theorem

## Provenance and scope

[Article, 25 December 2026](https://www.mmaaz.ca/writings/tensorgeometry.html). Read the full article, including its examples and references. It interprets Strassen's asymptotic spectrum through primal/dual conic optimization, then places tensor-wire costs into CAT(0) and Euclidean geometry. Its applications discuss the matrix-multiplication exponent, sunflower bounds, and arithmetic tensor geometry. These are explanations of external results, not new independent proofs in this article.

Primary-source paths linked by the author:
- [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), November 24.
- [The matrix multiplication exponent is nine fourths](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf), November 24.
- [An exponential bound for sunflowers](https://github.com/openai/math/blob/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf), November 24.
- [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf), December 11.
- [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) (article's primary-source citation; see article for the current link).
- [Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds](https://arxiv.org/abs/2610.34273), October 2026, cited for the relationship to copositive/Max-Cut relaxations.

The article reports these preprints' headline claims. This intake did not independently reproduce their formal proofs and does not upgrade any result to verified theorem status.

## Mathematical content and independent checks

The central input is Strassen duality: normalized nonnegative monotone semiring characters on tensors separate failures of asymptotic restriction. Their additive direct-sum and multiplicative product rules convert construction costs into prices; logarithms convert product cost into addition. The article links geometric placements to certificates for the obstruction direction. The imported CAT(0), Euclidean realization and tripod theorems are essential; ordinary conic separation alone does not prove that multiplicative characters suffice, and the Euclidean certificate family need not exhaust the spectrum.

Three elementary worked reductions were independently checked:

1. **Flattening limitation.** Let r=64. The rank of every flattening of the three-axis diagonal tensor is r. For a formal direct sum of three pair-wire tensors of size r, the rank along any fixed axis is 2r+1: two blocks contribute r and the third, 1. Thus 64 versus 129 cannot separate the target from the resource. With equilateral wire-price normalization, the geometric certificate has value 64 on the target and 3·16=48 on the resource. This last implication depends on the cited Euclidean spectral realization theorem.
2. **Sharp tripod optimization, conditional on the external inequality.** Put s=a+b+c and h=abc/(ab+bc+ca), with h=0 on the nonpositive-denominator boundary. For nonnegative a,b,c the following exact identity holds:
   
       s(ab+bc+ca)-9abc
       =a(b-c)^2+b(c-a)^2+c(a-b)^2 >= 0.
   
   Consequently h<=s/9 and s-h>=8s/9. Subject to s-h<=1, the objective 2s is at most 9/4. At a=b=c=3/8, s=9/8 and h=1/8, attaining that extremum. Exhaustive integer replay a,b,c in 0..64 checked 274,625 identities; the equality value was checked by rational arithmetic. This verifies the elementary optimization, NOT the tripod inequality for all spectral points or realization of its saturating spectral point. In particular, Euclidean three-point prices alone, where joint price is half the perimeter, give ratio 2, not the saturating 9/4 geometry.
3. **Sunflower toy reduction.** Independently exhaustively checked the characteristic-three expression 1-[i=j]-[j=k]-[k=i] modulo 3 against the all-equal-or-all-distinct predicate for all 262,144 triples of a 64-symbol alphabet. Under the imported spectral price bound the article's 49^k example follows exactly. This is a check of the finite encoding and arithmetic, not a verification of the full alphabet-independent sunflower theorem.

## Transfer into NIGHTFALL

The important correspondence is between *constructive realization* and *obstruction certification*, not simply between two uses of the word geometry. In [the five-layer unification](../FLAGSHIP_UNIFICATION_20261223.md), tensor restrictions belong to the allowed-transformation layer, spectral characters to a monotone certificate layer, and asymptotic prices to a resource valuation. These layers must not be conflated. The Calculus of Structure's min-plus arc law and tensor threshold multiplication at point obstructions are examples of the compositional structure worth comparing; they are not automatically Strassen characters.

A concrete research program:

- Define a semiring of precisely specified observation/recovery tasks, including disjoint combination and independent composition, with a preorder induced by permitted reductions. Prove the order axioms, cancellation, and suitable boundedness before invoking any asymptotic-spectrum argument.
- For each proposed task invariant, prove normalization, additivity, multiplicativity and monotonicity; use counterexamples to reject mere analogies. The certificate filtration might induce a monotone valuation in a restricted model, but a theorem proving separation/completeness is a separate obligation.
- Keep dual certificates distinct from primal witnesses. A separating price rules out a conversion; a matching upper and lower bound certifies an optimum. Neither finding one family of separating prices nor showing a geometric analogy yields a universal constructive realization rule.
- Interpret the three-legged optimization as an exact finite extremum *within its proved model*. It is not evidence by itself that three primitive operations generate all physically realizable observations, nor that three are universally minimal. Any claimed bridge to the flagship's three-primitive basis requires an explicit faithful operation-preserving map and proof of minimality under declared resources.

For computational optimization, including exact-cover solvers, the analogous discipline is to record incumbent cost and dual-relaxation bound separately and exploit a gap by designing an actual admissible primal construction rather than treating a stronger bound or a faster proof as an improved incumbent.

No third-party source text or code copied, no new NIGHTFALL proof or priority claim, no manuscript or passport status changed. 
