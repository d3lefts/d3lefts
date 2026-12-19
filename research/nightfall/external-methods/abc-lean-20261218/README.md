# Root-of-unity quotient and uniform power separation — downstream method note v1

External source and audit: [Sernau abc-lean intake](../../external-ingestions/2026-12-18_ABC_LEAN.md). This note is a NIGHTFALL **conditional downstream derivation** using an upstream mathematical interface, not a kernel-checked new theorem, no novelty/priority claim. The source interface itself was inspected but not independently compiled. The earlier finite-to-infinite and polynomial-observation programs motivate this representation; there is no implication from GSP or the observation calculus to the arithmetic premise.

## Exact interface

The pin is [PowerSum.dotProduct_pow_ne_zero](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/PowerSum/LowerBound.lean), relative to [the number-field small-interpolants instance](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/Range.lean).

For fixed number field K and r, choose a growth scale τ and a level t so r≤τ.dim(t) and [K:Q]≤τ(t). The theorem says for nonzero bases b_i∈K with ratios b_i/b_j not roots of unity for i≠j, and a nonzero coefficient vector a, the sum ∑a_i b_i^n is nonzero when n≥2^(τ(t+14)) A, A≥log|disc K| and A≥τ(t+5)^r(1+h(a)); h is the absolute projective logarithmic height. The actual Lean declaration has the exact finite-cardinality, degree, discriminant, growth-scale and nondegeneracy premises. The crucial uniformity is independence from heights of the b_i. Use the noncancellation theorem, not the separate quantitative modulus bound, whose exponent does depend on base heights. The single-field instance is in the pinned upstream source, not supplied by an unproved NIGHTFALL assumption.

## Finite alphabet theorem candidate

Let μ=μ(K) be all roots of unity of K, a finite cyclic group of order q, and F=μ∪{0}. Fix an arity m≥1 and coefficients c=(c₁,…,cₘ)∈K^m. Set
- P_{n,c}(x)=∑ c_j x_j^n, x∈K^m;
- L_c(u)=∑c_j u_j, u∈F^m.

**Conditional on the above upstream uniform noncancellation theorem:** for all sufficiently large positive integers n, P_{n,c} is injective iff gcd(n,q)=1 and L_c is injective on F^m. A single threshold for fixed K,m,c suffices for all inputs x,y and all such n. This statement does not require any bounds on the heights of inputs.

Proof:
1. Given P_{n,c}(x)=P_{n,c}(y), discard zero bases and group the remaining at most 2m bases by the relation b~b' iff b/b'∈μ. Choose a representative β_C for each nonempty class C. Thus distinct representatives have non-torsion ratios.
2. For class C let u_{C,j}=(x_j/β_C)^n if x_j is nonzero and belongs to C, and 0 otherwise; define v similarly from y. These are vectors in F^m. The contribution of C to the collision is β_C^n A_C, where A_C = L_c(u_C)−L_c(v_C). Therefore ∑_C A_C β_C^n=0.
3. All A_C lie in the fixed finite set D_c = {L_c(u)−L_c(v):u,v∈F^m}. Even as n varies and representatives change, all nonzero coefficient tuples of length at most 2m lie in a fixed finite collection, so their projective heights have a uniform maximum. Choose τ,t for 2m and [K:Q], and A large enough for the discriminant and the maximum of τ(t+5)^s(1+h(a)) over every nonzero tuple a∈D_c^s, 1≤s≤2m. Choose an integer threshold at least 2^(τ(t+14))A and at least one. If all x,y are zero there is nothing to prove. Otherwise the upstream theorem implies every A_C=0. This is the coefficient-grouping certificate; it is independent of heights of the original bases. Conversely vanishing of every A_C plainly implies a collision.
4. If L_c is injective then u_C=v_C for every class. If gcd(n,q)=1, the n-th power permutes μ, so corresponding nonzero x_j,y_j in a common class are equal. Zero coordinates agree as well; hence x=y.
5. If gcd(n,q)>1, some ζ≠1 in μ has ζ^n=1. Distinct inputs differing in one coordinate from 1 to ζ collide. If gcd(n,q)=1 but L_c is not injective, distinct u,v∈F^m with L_c(u)=L_c(v) have distinct coordinatewise n-th roots in F; those inputs give a collision. Both necessity arguments hold for every positive n with their stated premises.

For m=2 with c=(1,k), this recovers the earlier exceptional coefficient classification. The exceptional set is {0} together with all ratios d₁/d₂ for nonzero d₁,d₂ in F−F. A sign does not change the set since F−F is symmetric. Over Q there are 7 exceptions, over Q(i) 21. See exact finite tests below. This derivation is a new **route** to the prior NIGHTFALL classification, not a claim that the earlier result or a broader result is novel. It directly uses the source's power-sum theorem in place of a separate Northcott-bounded height alphabet argument.

## Arbitrary arity: explicit finite-alphabet coefficients

For a chosen complex embedding of K define δ=min{|u−v|:u,v∈F, u≠v}>0 and M=max{|u−v|:u,v∈F}≤2. Pick an integer B≥2 with B−1≥M/δ. Set c_j=B^(j−1). If two distinct F^m inputs had identical weighted sums, their largest differing coordinate j would contribute at least δ B^(j−1), while all lower ones contribute at most M (B^(j−1)−1)/(B−1)<δ B^(j−1). Contradiction. Therefore these weights give a finite-alphabet injection for every m, and, conditional on the source theorem, homogeneous polynomial injections K^m→K for all sufficiently large n coprime to q (for each fixed m). This is an existence/threshold statement, not a practical decoder, not a bijection, and not a bound uniform in m. For Q and Q(i), δ=1, M=2, so B=3 suffices.

The same grouping mechanism applies to a fixed homogeneous diagonal relation ∑c_j x_j^n=0: after partitioning by μ-classes, each class must satisfy its own finite relation on F. Degenerate coordinates and all-zero tuples are treated explicitly; projective equivalence and dimension of strata are additional questions, not automatic consequences of this note.

## Evidence and test instructions

- `python3 audit.py /path/to/pinned/abc-lean --index-out theorem-index.json` checks seven exact Git blob hashes, and confirms statement, challenge, comparator and type-binding names and expected guards. The companion index identifies each proposition's module and statement location. Actual Lean acceptance remains a separate step.
- `python3 check_finite_alphabet.py`: exact rational/Gaussian arithmetic. Recomputed exceptional coefficients 7 and 21 and explicit collisions for each; verified n-th power permutation criterion for n=1,…,12, finite weighted maps of arity 1–6 (729 and 15,625 inputs at arity 6), and a failing 1,2-weight control. This tests only finite algebra, not the asymptotic noncancellation premise. The run is archived in finite-alphabet.log.
- The source-level audit's mutated-Check negative control rejected a single appended newline via the pinned blob mismatch.

## Operator record and discovery graph

Problem: effective injection and diagonal-power rigidity.
Representation: quotient by torsion in K×; finite alphabet F and coefficient difference set D_c.
Mechanism: fixed-field, bounded-arity noncancellation for non-torsion ratios, followed by a finite obstruction problem.
Operator: classify root-of-unity patterns first; choose weights eliminating finite collisions; apply noncancellation for each quotient class. Cost: finite set size up to |F|^(2m), huge external explicit exponent threshold; exact enumeration is optional for the proof.
Certificate: source theorem pin plus exact coefficient vectors and root-of-unity equivalence partition, finite alphabet injectivity proof; negative controls above.
Limitations: no build or independent theorem referee; finite tests do not prove the infinite implication; no efficiency or novelty claim.
Transfer: previous number-field classification, effective diagonal rigidity, multi-input observation maps, Skolem's residue classes. The direct common source branch is effective subspace→power-sum separation; integer recurrence zeros require additional characteristic-root and period arguments. Do not assume all recurrence positivity cases or stable numerical recovery.

Next experiment: formalize the grouping lemma independently (finite sums, equivalence relation, representative selection, μ-power automorphism), prove finite weights in Lean, and import the pinned LowerBound theorem as a distinct dependency. Compare exact threshold from this proof to the earlier four-term route; preserve both. Stop at a reproducible compilation or semantic blocker. No active NIGHTFALL proof passport or theorem count is upgraded until the bridge and underlying import are independently checked.
