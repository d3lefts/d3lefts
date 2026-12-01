# The linear-source law: consolidated dossier and attack plan

**1 December 2026.** Consolidated from the repository (main and archived PR branches, #946–#1296) and a dated external search. Compiled by Claude for the research owner.

**Status labels:**
* **Lean**: kernel-checked theorem in the repository.
* **paper**: written proof, not independently reviewed.
* **refuted**: author-side counterexample.
* **ext**: external published or preprint result.

Nothing here is newly proved.

## 1. Setting and the law

Let s be uniform in F₂^m. A row set R ⊆ F₂^m ∖ {0} gives observed bits x_g = ⟨g, s⟩ for g ∈ R, accessed through a standard (phase or bit) oracle. A T-query acceptance probability, written as a function of s, has its spectrum inside d·R, where d = 2T and r·R denotes the sums of at most r rows (including 0).

* **Subspace number:** N_r(R) = max { dim V : V ≤ F₂^m, V ⊆ r·R }.

**Linear-source law (LSL).** For every R and T,

> Obs_{𝒬_T}(R; ε, δ) ≍ poly(T, 1/ε, 1/δ, N_{poly(T)}(R)),

with polynomial slack in T on the lower side.

**Equivalent working form (Theorem Q reduction).** LSL's upper side follows from a *linear Aaronson–Ambainis inequality*. Fix a row family closed under quotients by spans of queried rows.

**(★)** If F : F₂^m → [0,1] has spectrum in d·R and Var F ≥ τ, then some row g has Inf_g(F) ≥ γ, where γ = poly(τ / (d·N)).

Here, after quotienting by the span W of the queried rows:
* the row norm of a class κ is ‖κ‖_R = min { number of rows summing to v : v ∈ κ };
* Inf_g(F) = Σ { c_κ² : ‖κ + g‖ < ‖κ‖ };
* the potential Φ = Σ_κ ‖κ‖ c_κ² satisfies Var F ≤ Φ ≤ d·Var F, and querying g lowers E[Φ] by at least Inf_g.

For independent rows, (★) is exactly the Aaronson–Ambainis inequality.

**Necessity of N.** A flat subspace V ⊆ r·R of dimension k admits a bent predicate on the V-coordinates, which kills every row influence (≤ 2^{−k}) while Var = 1/4. So (★) can hold only with N in γ.

## 2. What is proved

| Result | Content | Status | Source |
|---|---|---|---|
| Lower side (Thm C) | If V ⊆ r·R has dim k, an r-query algorithm (BV on V, then a bent predicate) forces ≥ k/2 − O(1) classical *parity* queries; ≥ 3/8 failure for q ≤ k/4 | paper | #948 `LINEAR_NECESSITY`, #953 |
| Exact secret recovery | Optimal T-query success probability for recovering s is \|T·R\|/2^m | ext | Copeland–Pommersheim, Quantum 5 (2021) |
| Thm A (local independence) | Rows with dual distance > h(T) inherit the product simulator | paper; the distinguishing version is folklore | #948 |
| Thm B (frames) | A (c, c′, h)-frame gives cost poly(T, Λ_T) | paper | #948 |
| Thm F (balanced) | If covering radius ≤ p(dual distance), advantage is all-or-nothing and LSL holds | paper | #948 `BALANCED_CLASS` |
| Thm M (direct sums) | Locally equivalent to a direct sum of balanced blocks: two-sided, polynomial losses; block count irrelevant | paper | #948 `MERGING_DIRECT_SUMS` |
| Bounded doubling | rank R ≤ N₄ + 2K¹² + 8K²⁴ (PFR + Bogolyubov); LSL holds | paper | #952 (merged) |
| K-free circuits | Direct sums of circuits: Λ_T ≤ 2 max(1, h(4T) − 1) | paper | #958 (archived) |
| T = 1, any R | Cost ≤ 2μ/(ε²δ), with μ the ordered pair-XOR multiplicity | paper (+ exact checks) | #948 Thm I, #960, #962 |
| T = 1 row influence | max_g Inf_g ≥ v³/(64μ²), i.e. (★) at d = 2 with μ in place of N | paper | #961 (archived) |
| T = 2, any R | Cost O((√B + √M)²/(ε²δ)), with B the primitive four-fiber count | paper | `STRUCTURAL_TWO_QUERY_PRIMITIVE_FIBER_CRITERION` |
| **Bounded arity, all T** | Rows of weight ≤ w in some basis: dimension-free cost via Boolean Bohnenblust–Hille at degree wd. **All graph-edge sources (grids included), every T, no girth condition.** | paper; BH ext | #1229 Thm B (merged) |
| Tensor rows, all T | Cost O(L^{2T−1}/(ε²δ)); connected-cluster exponent 2d − 2 + 2e_d | Lean (v4.0) / paper | *Nullity* paper, #1229, #1257, #1296 |
| High-girth graphs, all T | Dual-distance exact risk transfer | paper | #1130 |
| Subcube flats | The largest subspace inside R ∪ {0} for subcube rows has dimension exactly 2 | paper | #948 Prop R |
| Tensor subspace-evasiveness | \|R_L ∩ W\| ≤ (dim W)^{log₂ 3}, for all L and all W | **Lean** | #977 |
| Tensor short sums | N_r = O(r log m) | paper | #948 `SUBCUBE_FAMILY` |
| Tensor secant fibers | Quotient-fiber bound 1 + 12L(q+1)⁴ | paper (cover only in Lean) | #980 |
| Rank-one rows xyᵀ | N_r = ra (Flanders); cost ≤ a² | paper | #948 `TOWERS` |

### 2b. Additional bounds found in the second sweep (whole repository)

**Upper side.**

| Result | Content | Status | Source |
|---|---|---|---|
| All-order physical tensor simulation | Actual complex path/Born expansion through to a classical simulation terminal | **local Lean** (`Nightfall.AllOrder.Quantum.physical_tensor_simulation`; axioms propext, Classical.choice, Quot.sound only) | `all-order-tensor-physical-20261125/` (#1232) |
| Primitive fiber localization, all fixed order | For R(q, L): linearly independent m-sets with XOR f number O_{q,m}(L^{2m−2}), via Lovitz–Petrov Cor. 21; sharp for pure f | paper | `robust-static-wyner-20261125/FIVE_FRONTIERS.md` §B |
| Exact leaf-moment risk transfer | For a fixed tree partition, the uniform risk multiplier κ is characterized exactly by leaf masses, means and variances, even for singular laws | paper (elementary) | FIVE_FRONTIERS §C |

**Lower side and obstructions.**

| Result | Content | Status | Source |
|---|---|---|---|
| **Transcript-rank lower bound** | Any exact original-query compiler on a linear source pays ≥ the rank of its requested labels on every input; the online innovation compiler attains this | paper; mechanism classical (parity-tree direct sums, CCC 2025) | FIVE_FRONTIERS §A |
| **Non-primitive fiber explosion** | For q = 2 and f = (1,…,1) there are 3^{L−1} − 1 non-primitive four-row supports with XOR f. No polynomial all-support count exists at fixed order; **quantum path cancellation is essential** | paper (explicit) | FIVE_FRONTIERS §B |
| Static representation obstruction | Every exact or approximate query-local static representation of tensor sources has exponential b·r·(1 + C_W) | Lean (#1212) / paper (#1228 robust) | Paper VI; `robust-static-wyner-20261125/PROOF.md` |
| Code mixture bound | A uniform [N, k] code with dual distance d⊥ ≥ br + 2 needs K ≥ 2^{k−N+N/r} product components; parity attains the bound exactly | paper | `formalization/product_space/WYNER_SIMULATION_BOUNDARY.md` |
| Robust parity mixtures | K ≥ (1 − 2δ)·2^{m−1} at TV distance δ | paper; cf. Ahmed et al. arXiv:2607.27529 | same |
| Dense Hadamard no-go (product setting) | Support-graph certificates cannot detect sharp behaviour; signed cancellation must be used | exact | `2026-11-heterogeneous-graph-overlap/HADAMARD_DENSE_NO_GO.md` |
| Exact recovery capacities | Finite-field phase codes: transcript capacity gives exact adaptive query complexities and adaptive vs nonadaptive separations | paper (finite tables in Lean) | *Exact Adaptive Phase Retrieval Over Finite Fields*; `papers/specialized-complexity` |

**Consequences for the plan.**
1. At T = 1, pair fibers are automatically primitive, so a pair-multiplicity energy argument is sound.
2. At T ≥ 2, any fiber-based measure must be **cancellation-aware**: it must count primitive supports only, as #1068, #1114 and #1229 do. The non-primitive explosion shows that a support-count invariant cannot work.
3. The lower side has three distinct repository mechanisms: flat subspaces (Thm C), transcript rank (exact tasks) and the Route 1 converse (C_W). An LSL proof must show that flat subspaces are the only one that matters for bounded-degree estimation.

## 3. What is refuted (and why it matters)

* **Frames are not the upper-side mechanism.**
  * Grids: N_r ≤ 2r, yet every high-girth frame costs ≳ √L (#954).
  * Tensor rows R(q, L): N_r = O(r log m), yet Λ_T ≥ m^{1−η} (#956–#958, Theorem H).

  Since both families are cheap through bounded arity or fibers, the refutations constrain the *mechanism*, not LSL.
* **Naive iteration of T = 1 orthogonality fails at T = 2.** An explicit two-oracle circuit has parallel frequency-state vectors (#962).
* **Approximate local independence is unsafe.** Fourier Checking is almost k-wise independent yet admits quantum advantage (`PRIOR_ART_LINEAR`). Any approximate form of Theorem A must keep exact local structure.
* **Static Wyner and mixture measures are not the measure.** The diagonal mixture has exponential mixture rank but C_W < 2 bits (#883, Lean; #946). Random codes have C_W = m but no advantage (#948).

## 4. External prior art (dated search, 1 Dec 2026; abstracts only)

| Work | Relation |
|---|---|
| Copeland–Pommersheim, *Quantum query complexity of symmetric oracle problems* (Quantum 5, 2021) | Exact secret recovery \|T·R\|/2^m. Cite; not ours. |
| Girish–Tal–Wu, *Fourier growth of parity decision trees* (CCC 2021, arXiv:2103.11604); *structured F₂-polynomials* (arXiv:2107.10797) | Level-ℓ Fourier ℓ₁ bounds for parity decision trees; k-fold Forrelation needs Ω̃(n^{1−1/k}) parity-tree depth. **Best available lower-bound tool against parity queries**: the right instrument for a lower side beyond flat subspaces. |
| Bogdanov, *Classical simulation of one-query quantum distinguishers* (ECCC 2023/108) | General one-query simulation for *distinguishers*. Must be compared with #948 Thm I (T = 1, pair multiplicity) before any T = 1 priority claim. |
| Escudero Gutiérrez–Saucedo–Palazuelos (arXiv:2609.05201) | cb-BH; exp(O(t)) nonadaptive simulation almost everywhere; the address function limits BH-only approaches for general bounded polynomials. |
| Slote–Tseng–Volberg, *An m^{2.943} BH bound on the Boolean cube* (arXiv:2609.21144, draft) | Polynomial-in-degree BH constant. **Would directly improve #1229 Thm B's constant.** |
| Defant–Mastyło–Pérez (arXiv:1706.03670); Lovitz–Petrov (Forum Math Sigma 2023) | Tools in #1229; credited there. |
| Decoded Quantum Interferometry (arXiv:2408.08292 and follow-ups: 2411.12553, 2510.06603, 2610.02145; complexity critique 2509.14443) | Quantum advantage driven by **dual-code decoding** structure in optimization. Same objects (codes, duals, syndromes), different task. Possible source of hard families and a framing to cite. |
| Girish–Mittal–Nehoran–Raz (arXiv:2609.35327) | Biased products and slices; not codes. |
| Gowers–Green–Manners–Tao (PFR); Sanders (Bogolyubov–Ruzsa) | Additive-combinatorics engine of the bounded-doubling case. |

**Priority assessment.** No external work found characterizes quantum query advantage over uniform linear-code inputs by sumset or subspace structure. The PR #948 prior-art note reached the same conclusion on 19 November 2026. Full-text checks of Bogdanov 2023 and Girish–Tal–Wu are still required.

## 5. Where the law is open

Every family the repository has tested is either cheap or advantaged, consistently with LSL. Every *known* mechanism needs one of the following:
* exact local independence (Thm A);
* a frame (Thms B, F, M; bounded doubling);
* bounded arity in some basis (#1229 Thm B);
* bounded fiber multiplicity at fixed T (T = 1, T = 2, tensors).

**The open region:** row sets with small N_{poly(T)}, unbounded arity in every basis, no cheap frame, and unbounded primitive fiber multiplicity at some fixed T ≥ 3. No such family has been exhibited.

**Two precise open statements.**
1. **(★) for quotient-closed families.** #961's T = 1 influence bound degrades under quotients by a factor 2^{dim W} (quotient collision transfer). A quotient-uniform version is the missing step for an adaptive T = 1 law that depends only on N. Subspace-evasiveness (#977) is the natural tool for the tensor case.
2. **Combinatorial bridge (circuit-cover form).** Small N_{poly(T)}(R) should imply a polynomial circuit-cover number K_d(R) together with polynomial primitive multiplicity. These are the hypotheses of #1229's abstract transfer: circuits of size ≤ d partition into K collections of block-local circuits with bounded block size. This replaces the refuted frame conjecture with the mechanism that actually works on tensors.

## 6. Attack plan

**Phase 1: map the open region (computation, days).**
* Build candidate families with unbounded arity and small short-sum subspaces. Candidates:
  * symmetric rank-one (Veronese) rows xxᵀ;
  * Grassmannian / Plücker rows;
  * Reed–Muller evaluation rows;
  * tensor rows over F₂^q with q > 2;
  * products and towers of the above.
* For each, compute N_r (exact search for small m), pair and primitive multiplicities, and the circuit-cover structure. Check membership in every proved class (§2).
* **Output:** the first family outside all known mechanisms, or evidence that none exists in these classes.

**Phase 2: upper side.**
* Prove the circuit-cover form (§5, item 2) on any family Phase 1 finds. Otherwise prove it in general for row sets whose short circuits come from a bounded number of "local" relation types (tensor-like matroids).
* Separately, attempt quotient-uniform (★) at T = 1 using subspace-evasiveness.
* Incorporate the polynomial BH constant (Slote–Tseng–Volberg) into #1229 Thm B.

**Phase 3: lower side and falsification.**
* For any Phase 1 family not covered, search exactly for T = 3 algorithms whose acceptance resists classical estimation.
* Use Lemma S-type Fourier ℓ₁ and Girish–Tal–Wu level-ℓ bounds against parity trees, rather than the subspace bound.
* A family with small N and genuine advantage refutes LSL and is a new quantum speedup without additive structure. That would itself be a discovery.

**Decision rule.** Stop Phase 1 when one family falls outside every mechanism. Then run Phase 2 and Phase 3 on that family in parallel. Whichever succeeds first determines whether LSL is promoted to a theorem program or replaced.
