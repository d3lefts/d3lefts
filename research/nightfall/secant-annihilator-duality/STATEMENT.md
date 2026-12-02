# Secant–annihilator duality

> **Scope note (revised 2 Dec 2026).** The kernel–secant intersection identity has classical linear-algebra antecedents, and its abstract form is not claimed as new.
>
> The contribution is a task-relative duality framework. A task is represented by its admissible secant geometry, an interface by its observation operator and kernel, and recoverability becomes exact geometric separation. The framework applies uniformly across linear observation, phase retrieval, marginal reconstruction and quantum state determination. It comes with a quantitative theory of the cost of separation: recovery thresholds, transcript capacity, fiber multiplicity, and the representation-minimized (intrinsic) fiber correction of §3a.
>
> Domain-specific secant identifiability frameworks exist: algebraic phase-retrieval injectivity, tensor decomposition, the null-space property. A priority read must confirm the cross-domain, task-relative and representation-minimized formulation. SA-Q\* (§3a) is a conjecture. Within observation cost, this framework is complementary to CI (`../observation-unification/MEASURE.md`) and is not superseded by it.

**NIGHTFALL unifying statement, draft v0.1, 1 December 2026.** Research owner: Devin J. Wright. Drafted with Claude.

**Status:**
* Theorem SA and its graded form are proved in `project/SADCore.lean`. The kernel receipt passed: run 46591026588 (diagnostics and uncached replay, named axiom audit of six declarations). This covers the abstract duality only, which is classical linear algebra.
* The instance catalog cites existing NIGHTFALL results, with their own certification status.
* Conjecture SA-Q is open.
* The exact abstract duality is classical linear algebra: compare the null-space property in compressed sensing, lifted phase-retrieval injectivity, and quantum tomography under prior information. The claimed contribution is the cross-domain instance catalog and the quantitative law.
* External prior art is not yet read in full.

## 1. Principle

Every NIGHTFALL result has the same anatomy:
* a hidden object x;
* a graded interface of local observations;
* a task;
* an exact threshold, with an explicit witness one level below it.

The interface becomes linear after a **lift** x ↦ ℓ(x) ∈ V:

| Domain | Lift |
|---|---|
| source law | its mass/moment vector |
| quantum state | its density matrix |
| vector x up to sign | xxᵀ |
| curvature | the Riemann tensor |

Observations at level k are a linear map O_k, with **annihilator** A_k = ker O_k. The task τ has **secant set**

> Sec(τ) = { ℓ(x) − ℓ(y) : τ(x) ≠ τ(y) }.

**Theorem SA (exact duality, Lean).** O_k determines τ if and only if A_k ∩ Sec(τ) = ∅. Equivalently, τ factors through O_k. A point of the intersection is exactly a witness pair: two task-distinct objects with identical observations.

**Theorem SA-G (graded, Lean).** For decreasing annihilators A_0 ⊇ A_1 ⊇ ⋯:
* determination is inherited upward;
* the threshold k* = min{ k : A_k ∩ Sec(τ) = ∅ } is attained;
* every k < k* carries an explicit witness in A_k ∩ Sec(τ).

Lean declarations (namespace `Nightfall.SecantAnnihilator`): `determines_iff_annihilator_secant`, `determines_iff_factors`, `not_determines_iff_witness`, `DeterminedAt.mono`, `witness_of_not_determinedAt`, `threshold_sharp`.

## 2. Instance catalog: NIGHTFALL thresholds as computed intersections

| Instance | Lift / interface / annihilator | Task and secant | Threshold (witness) | Source of the computation |
|---|---|---|---|---|
| Low-degree query risk | law ν; order-k marginals; signed measures with vanishing ≤k marginals | risk profile of degree-d targets under depth-q trees (linear in ν) | k* = max(2d, d+q); witness: 2d signs with product +1 | PR #988 Thm 1 + converse; Lean `LocalMomentRisk.exact_squared_risk_transfer` |
| Binary linear sources | uniform law on a coset of C; marginals; characters of the dual code D = C^⊥ | as above | marginals uniform below the dual distance | `DUAL_DISTANCE_GRAPH_PHASE_RISK_SIMULATION_20261122.md` A1 |
| Geometry Before Coherence | density matrix on code space; reduced states on ≤k sites; coherences \|x⟩⟨y\| with \|x ⊕ y\| > k | geometry (diagonal) vs full state | geometry at 3 (dual distance); coherent state at 2^L (distance); full rank at 2·3^(L−1) | GBC v4.1; Lean `marginal_eq_below_distance` |
| Parity camouflage | law; marginals; the top parity character | heat-bath influence vs moments | order n−1 sees nothing | `PARITY_CAMOUFLAGE_20261113.md` |
| Real phase retrieval (fixed frames) | xxᵀ; readings aᵢᵀXaᵢ; symmetric matrices orthogonal to all aᵢaᵢᵀ | x up to sign; secant = {xxᵀ − yyᵀ}, rank ≤ 2, signature (1,1) | 2n−1 | Phase-retrieval paper (algebraic thresholds Lean-certified) |
| CSP curvature probes | Riemann tensor (20-dim); probe responses | full Riemann vs trace-free Ricci (null-cone) | 20 probes; 9 null-cone coefficients for trace-free Ricci, where the annihilator contains Weyl directions | CSP paper |

The two GBC thresholds are the cleanest display of the duality. The classical (diagonal) part of the object sees the **dual distance** (3). The coherent part sees the **distance** (2^L). These are the two sides of one code, read off one annihilator.

**Outside the exact linear form:** the *continuity* threshold for adaptive phase retrieval needs equivariant topology on top of SA, so the annihilator must avoid the secant set continuously along histories. The shuffle-forcing paper is not claimed as an instance.

## 3. Quantitative law: secant fiber multiplicity

Exact SA says that the secant meets the annihilator nowhere. The query-cost results measure **how heavily it meets it**. For a binary row source (hidden s uniform, observations a·s for a ∈ R, annihilator = zero-sum subsets of R), a degree-k product of observations is the character of the sum of its rows. The secant–annihilator collisions are therefore the fibers of the sum map. The repo already defines their sizes:

* pair multiplicity M(R) = max_{z≠0} #{(a,b) ∈ D² : a+b = z};
* primitive multiplicity B(R): quadruples summing to z with no zero-sum subcollection;

where D = R ∪ {0} (`STRUCTURAL_TWO_QUERY_PRIMITIVE_FIBER_CRITERION_20261122.md`).

**Known upper bounds** are all of the form query cost ≤ poly(1/ε, 1/δ) · poly(fiber multiplicity):
* two-query circuits: O((√B + √M)²/(ε²δ)) (paper-level);
* tensor rows at every fixed degree: sharp primitive exponent d−1, giving O(L^(d−1)/(ε²δ)) (Lean-certified, *Nullity Spectral Projection* v4.0);
* sources with no short zero-sum sets: fibers are trivial, so the bound is independent of |R| (Corollary B).

Rank-only invariants of the annihilator, such as generalized Hamming weights, are not the right measure. The tensor annihilator is spanned by weight-3 relations, so rank-only measures are exponential in L while query cost is polynomial. The fibers, which see the annihilator only through the secant, are polynomial.

**Conjecture SA-Q (fiber law).** For binary row sources and T-query acceptance probabilities, the classical query complexity at accuracy (ε, δ) is polynomially equivalent to the primitive 2T-fiber multiplicity μ_{2T}(R) of the secant over the annihilator:

> μ_{2T}(R)^c / poly(T, 1/ε, 1/δ) ≤ Q_class ≤ poly(T, 1/ε, 1/δ, μ_{2T}(R))

for some absolute c > 0. The upper half is proved at T = 2 (paper-level) and for tensor rows at every T (Lean). **The lower half is the open content.**

**Tests:**
1. Find row families with a large primitive fiber and prove a matching classical lower bound, via Forrelation-type constructions.
2. Check that no family with a large primitive fiber is classically easy.
3. Extend μ beyond row sources to general laws, using the level-wise moment certificates of `UPSTREAM_DIMENSION_CONTROLLED_TRANSFER_20261122.md` as the non-linear analogue of fibers.

## 3a. SA-Q as stated is false (1 Dec 2026)

**Counterexample (pairwise-sum rows).** Let V = F_2^m and R = {e_i} ∪ {e_i + e_j : i < j}.
* The pair fiber multiplicity is **M(R) = 2m**, verified exactly for m = 3, …, 10 by `check_pair_fibers.py`. For z = e_i + e_j the fibers are (e_i, e_j), (z, 0) and (e_i+e_k, e_k+e_j) for every k ≠ i, j, each in both orders. The primitive quadruple count grows polynomially in m as well.
* The classical cost is nevertheless **O_T(poly(1/ε, 1/δ)), independent of m**. Each observed bit X_{e_i+e_j} = s_i ⊕ s_j reads two coordinates of the product latent s, and s_i = X_{e_i} costs one query. A T-query acceptance probability f(X) therefore becomes a function of interaction degree ≤ 4T in the independent bits s. The certified product simulator (`ProductSimulation.simulation_degree`, depth O(d⁶ε⁻³δ⁻⁵ᐟ²) with d = 4T) applies, querying only rows e_i.

So any lower bound of the form Q ≥ μ_{2T}(R)^c / poly(T, 1/ε, 1/δ) fails. The Hadamard family R = V∖{0} fails it exponentially: M = 2^m, while querying a basis costs m.

**Diagnosis.** Raw fiber multiplicity also counts collisions caused by *local algebraic relations* among rows. A query-local reparametrization makes those harmless. The upper bound uses fibers correctly; the lower bound must use only collisions that survive every cheap reparametrization.

**Repaired conjecture SA-Q*.** Define the intrinsic fiber multiplicity

> μ*_{2T}(R) = min over exact query-local representations (b, r) onto a latent row family R′ of poly(b, r) · μ_{2bT}(R′),

with the identity representation always allowed. SA-Q* asserts that Q_class is polynomially equivalent to min(rank R, μ*_{2T}(R)). Both counterexamples above are consistent with it: pairwise sums give μ* = O(1); Hadamard gives rank = m. The upper half follows from Proposition R plus the existing fiber bounds. **The lower half is open.** Proving it requires a hardness construction for a binary row source at constant T, and none is currently known in the repository; Forrelation is not a binary row source.

## 3b. Theorem L: the lower half on subspace-complete row families

**Theorem L.** Let R ⊆ F_2^m ∖ {0}, and suppose R ⊇ U ∖ {0} for a subspace U of dimension k. Then there is a one-query (T = 1) quantum algorithm with acceptance probability f(s) ∈ {0, 1} such that every deterministic classical row-query tree that outputs f(s) to within ε < 1/2 with failure probability ≤ 1/4 under uniform s has depth

> q ≥ k − log₂(k + 2) − 3.

If R = U ∖ {0}, then rank R = k and querying a basis costs k, so Q_class = Θ(k) = Θ(rank R) while the quantum cost is 1. **This verifies the lower half of SA-Q\* (with c = 1) on the full-subspace family**, which is the maximal-fiber regime: M(R) = 2^k.

*Proof.*
1. **Quantum side (Bernstein–Vazirani on U).** Identify U ≅ F_2^k and write y ∈ F_2^k for the restriction of s to U in dual coordinates. Prepare the uniform superposition over a ∈ U. Query the oracle controlled on a ≠ 0; the a = 0 phase is +1. Apply Hadamards. The register is then exactly |y⟩. Accept iff g(y) = 1, so f(s) = g(y) for an arbitrary Boolean g on F_2^k.
2. **Reduction to parity trees on y.** Split s = (y, w) along a basis completing U. Under uniform s, y and w are independent and uniform. A row query returns a·s = α(a)·y ⊕ β(a)·w. For each fixed w, the classical tree is a depth-≤ q tree of affine parities of y. Rounding its output gives a Boolean predictor whose error, averaged over w, is at most the failure probability.
3. **Counting.** A depth-q affine parity tree on F_2^k with Boolean leaves is one of at most 2^{(k+2)2^q} trees. For a uniformly random g and a fixed tree, the error is an average of 2^k independent fair bits. Hoeffding gives Pr[error ≤ 1/4] ≤ e^{−2^k/8}. If (k+2) 2^q ln 2 < 2^k/8, a union bound leaves some g for which every such tree has error > 1/4 for every w, hence on average. This holds for all q ≤ k − log₂(k+2) − 3. ∎

**Scope.**
* The ingredients, Bernstein–Vazirani and parity-tree counting for random functions, are standard. The contribution is placing this family inside SA-Q\*, as the instance where the rank side of min(rank, μ\*) is tight.
* The separation is Θ(log |R|) versus 1, not superpolynomial.
* The general lower half, for families with large intrinsic fibers μ\* but no large complete subspace, remains open. The natural next target is a union of many small complete subspaces glued by sparse relations.

## 4. Relation to earlier drafts

This supersedes `../observation-unification/` (Conjecture U). U's rules (marginal shadows, representations, restrictions) are special mechanisms for clearing the secant set from the annihilator. SA states the duality directly, and SA-Q replaces U's certificate-completeness conjecture with a single fiber measure.

## 5. Next steps

1. Land the Lean core receipt.
2. Write adapters proving each catalog row as an instance of `determines_iff_annihilator_secant` from its certified source theorem: #988 and GBC first, then phase retrieval.
3. Define μ_k in Lean and restate the certified tensor bound as the SA-Q upper half.
4. Attack the SA-Q lower half on the test families.
5. Read the external papers before any novelty claim, starting with arXiv:2603.29256.
