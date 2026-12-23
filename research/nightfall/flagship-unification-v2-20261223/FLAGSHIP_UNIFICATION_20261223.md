# NIGHTFALL flagship unification — 2026-12-23 v2.1 (draft)

Author: Devin J. Wright. Supersedes the 2 December note (v1–v1.3, `research/nightfall/FLAGSHIP_UNIFICATION_20261202.md`), whose sections A–D are carried over unchanged below. Devin J. Wright conceived and directed the research, coordinated the AI systems used, and reviewed all of the work. Claude and ChatGPT assisted with the mathematics, drafting and verification scripts. The Lean kernel is the checker for every result marked Lean.

## What changed from v2.0

1. The note is now the map of a four-part programme. *The Calculus of Structure* (published), *Real Conditions, Possibilities, and Probabilities* (RCPP, in preparation) and *The Geometry of Statistics* (GoS, in preparation) each own a part, and this note owns the code-state invariants of Sections A–D and the bridges between the parts (new section "The programme and its companions").
2. Section G is no longer open for linear parameter subspaces: RCPP's defect decomposition explains every recorded failure.
3. F3 is now an instance of a criterion: GoS's certificate–measurement correspondence says exactly when the certificate threshold equals the determination order. F3 holds for L ≥ 2 only, since at L = 1 the threshold is 2 and the order is 3.
4. F4 is answered for the seven-share encoding: the point certificate threshold stays 4 for every L (GoS).
5. New bridge F5: Sections C and D give the full code-space determination order of C_L, 2·3^(L−1), from Lean statements.
6. Corrections from the Flagship review of v2.0: layer 5 and F1–F3 are read over an infinite field K ⊇ F_2 (the threshold statement fails over F_2 itself); `cL_point_threshold` assumes an infinite field; two records missing from the repository's registry are added to the portfolio.
7. The Lean package, its counts and every Lean statement are unchanged.

Status of the companion citations: RCPP is cited from its core draft revision 2 and GoS from working draft v0.5, both dated 23 December 2026. Both are unpublished, so their theorem numbers may change; this version is a draft until they are released.

## What changed from v1.3

1. A fifth layer, the **certificate filtration** of an edit system, is added under the four layers of v1. Its theory is *The Calculus of Structure* (Zenodo, 23 December 2026, doi:10.5281/zenodo.25568388), every new result of which is proved in Lean (Section E).
2. Section F gives the first bridges (in Lean) between the certificate layer and Sections B and D: the saturation threshold of a point under a linear code is the minimum distance, it multiplies under tensor products of codes, and for C_L = [3,2,2]^⊗L it equals 2^L, the coherent determination order of *Geometry Before Coherence*.
3. Section G records what failed: for a linear subspace of parameters the threshold is neither the relative distance nor a packing number, so no general tensor law is claimed.
4. Sections A–D and F are now in Lean, apart from the steps listed in the Certification ledger.
5. The corpus is updated to the 15 community records of 24 November to 11 December plus the Calculus.

## Authority and scope

Corpus: the 15 records of the [Zenodo community](https://zenodo.org/communities/nightfall-research/records) dated 24 November to 11 December 2026, the two records added in the portfolio below, as listed in `papers/publications.json`, `papers/flagship-corpus.json` and the manuscripts' bibliographies, plus *The Calculus of Structure* (23 December 2026). The live community page was not read for this version, so a record added after 11 December that the repository does not cite may be missing. Preserve historical identifiers, receipts, manuscript versions and the distinction between validity, novelty, publication and independent review. No published file is changed by this note.

## The programme and its companions

Four documents share one representation of a system by its conditions C (sites, edits, budgets, admissible operations), possibilities P (feasible states and parameter sets) and probabilities M (laws and states observed through moments and marginals). Each owns one part, and each result has one home. The others cite it and do not restate it.

| Document | Owns | Layers | Main objects | Status |
|---|---|---|---|---|
| *The Calculus of Structure* (published, doi:10.5281/zenodo.25568388) | the certificate filtration of edit systems | (C, P), layer 5 | J_r(A), composition, saturation, transversal and staircase laws | every new result in Lean (Section E) |
| RCPP (in preparation) | passage from certificates to probabilities on linear codes | (C, P, M) | restriction defect, the moment space O_r, parity law for positive realization, coset blindness, certified series under products | Lean for the defect criterion (one inclusion as a hypothesis), the product law, coset blindness and positive separation; the rest written with exact checkers |
| GoS (in preparation) | what marginals determine | (C, P, M) | determination orders K(ψ_ζ), the spanning weights σ and h_D, parent Hamiltonian and stability, classical order, composition, four-part defect table | Lean for the code-side statements and the quantum determination orders; the rest written with exact checkers |
| This note | the code-state invariants and the bridges | layers 1–4, with 5 | components and centre (A), overlap identities (B), observable rank R_k (C), compositional filtration and tensor rank (D), bridges F, negative findings G | Lean for A–D and F (ledger) |

How the parts fit:

- **One integer per question.** For a binary linear code C, the minimum distance d is the certificate threshold (F1; the point case of RCPP's decomposition), the spanning weight σ is the order at which every phase state becomes determined (GoS), and the maximum weight is the order at which every code-space state is determined (F5). Always d ≤ σ ≤ max weight. For C_L these are 2^L, 2^L and 2·3^(L−1).
- **Section C here and GoS answer different determination questions.** C treats all code-space mixed states with the support known: determination holds exactly when every Weyl label has cost at most k. GoS treats one pure phase state among all density matrices, where the support is part of what must be determined.
- **Section B's V_k and RCPP's quotient.** The components of Section A are the cosets of V_k (`linear_component_iff`). RCPP's coset blindness says marginals on fewer than d_rel(W) qubits do not see coherence across W-cosets, the subspace version of the equal-marginals statement in Section B.
- **Section D and GoS Part 4.** The compositional filtration counts sums of low-weight words (`filtration_rank`). GoS identifies the rank ball of the generation–extraction duality with the syndrome image of a Hamming ball, and the classical determination order with its saturation point. For C_L the two meet in the tensor-rank filtration of Section D.
- **Defects.** GoS's defect table separates four ways certificate thresholds and determination orders can differ: nonreduced (RCPP), spanning (σ − d), support (h_D − σ) and intersection. Section G's subspace failures are the nonreduced row.

## Unified representation (five layers)

A problem is (source law, feasible states, task, permitted observations/transitions, cost, error, certificate). Five objects are attached to it, and none may be identified with another without proof:

1. a **quotient** specifying indistinguishability;
2. an **observable linear span** specifying direct measurements;
3. an **algebra closure** specifying compositional expressivity;
4. a **resource filtration** specifying actual cost;
5. a **certificate filtration** specifying which polynomial certificates of membership survive a budget of coordinate edits.

Layer 5 is defined as follows. Let K be an infinite field. An edit system is a set A ⊆ K^p with a polynomial encoding Φ: K^p → K^P whose pullback is surjective. For r ≥ 1 let Z_r(A) be the set of points of K^P reached from Φ(A) by changing at most r−1 coordinates, and put

    J_r(A) = Φ^* I(Z_r(A)) ⊆ K[a_1, …, a_p].

The chain J_1(A) ⊇ J_2(A) ⊇ ⋯ is the obstruction filtration. Its limit as the code grows is the differential power of I(A), the symbolic power in characteristic zero. A binary code is read over an infinite field K ⊇ F_2 through Φ ⊗ K. This leaves the coordinate forms, the minimum distance and every relative distance d_rel(W) unchanged (RCPP, extension of scalars). Over F_2 itself the vanishing ideals change (y² + y vanishes on F_2), so the statements below fail there for r ≥ 2. For a binary linear code C and A = {0}, J_r is then the ideal generated by products of r distinct coordinate forms; this is the point where layer 5 meets Sections B–D, whose objects are built from the same codes.


### E. Certificate layer: The Calculus of Structure (Lean)

Source: *The Calculus of Structure: A Mathematical Theory of Realization, Transformation, Composition, and Certification* (40 pp., Zenodo 23 December 2026, doi:10.5281/zenodo.25568388). Lean package `NIGHTFALL_calculus_of_structure_lean_2026-12-23.zip`, SHA-256 `cf022099f5671b2d0f94955273c9b72c9667a9e67357f8c438dea1e456e7f342`, Lean 4.36.0, Mathlib `fc4f59e5`. `bash verify_calculus.sh`: 300 audited declarations on the standard axioms only (propext, Classical.choice, Quot.sound), 23 negative controls rejected by the kernel. Classical results proved elsewhere enter as named hypotheses: (ZN) Zariski–Nagata, (HNTT) binomial expansion, (LC1)–(LC3) local cohomology, (LYU) Lyubeznik's values for points, (BS) Bruns–Schwänzl, (REG) openness of the regular locus.

| Result (monograph numbering) | Statement in one line | Lean declaration(s) |
|---|---|---|
| Prop 2.6 | point with a linear code: J_r is generated by r-fold products of coordinate forms | `obstruction_point` |
| Thm 3.7, Cor 3.8 | redundant encodings realize differential powers, degree-preserving, with explicit stabilization | `polarization_lift`, `stabilization_eq`, `stabilization_eventually` |
| Thm 4.5 | exact composition at every budget for block encodings, any field, arbitrary sets: J_r(A×B) = Σ_{i+j=r} J_i(A) J_j(B) | `obstruction_block` |
| Cor 4.8, Prop 4.10 | graded multiplicativity; monoidal functoriality | `obstruction_graded_equiv`, `obstruction_pullback`, `obstruction_assoc` |
| Thm 4.12 | arc orders of composites combine min-plus | `minplus_law` |
| Thm 5.1, Cor 5.3 | composite saturation iff both factors saturated; cutoff P_* ≤ p·max(1, max D_i) | `saturation_iff`, `saturation_iff_reg`, `comp_cutoff` |
| Thm 6.3 | transversal law: intersections of row sums are sums over minimal transversals, any field | `transversal_law`, `transversal_law_sets` |
| Thms 6.7, 6.9 | transverse composition; saturation decided by architecture (shared rows through r, singleton rows at r) | `transverse_composition`, `transverse_saturation_reg` |
| Thm 7.5 | staircase law: shifted max-plus bound on local cohomological dimension, exact under the gap criterion | `staircase_bound`, `staircase_exact_left`, `staircase_exact_right` |
| Ex 7.11 | determinantal staircase with cd 3 and projective dimension 2 | `determinantal_cd` (hyp. BS) |
| Props 8.1, 8.2 | no amplification; coupling gains stop at the saturation lengths | `no_amplification`, `coupling_limit` |

How layer 5 sits beside layers 1–4: Section A's components and Section B's spans V_k are combinatorial and linear invariants of the code, while J_r is an ideal of the parameter ring and is non-reduced (J_2 = (a^2) already for a point on a line). The two kinds of object first meet at a point with a linear code (Section F).

### F. Bridges between the certificate layer and Sections B and D

**F1 (point threshold = minimum distance).** Let C ⊆ K^n be a linear code of dimension k with coordinate forms ℓ_1, …, ℓ_n on K^k and minimum distance d, and let I_r be the ideal generated by products of r distinct ℓ_i (so I_r = J_r({0}) by Prop 2.6 when K is infinite; for a binary code take K ⊇ F_2 infinite). Then I_r = m^r if and only if r ≤ d.

*Proof.* (≤ d, known: Tohăneanu and the references in the monograph's Section 2.) A codeword of weight w vanishes on n−w coordinates, so r ≤ d means that every n−r+1 of the forms span (K^k)^*. Induct on r; r = 1 holds because all n forms span. For r ≥ 2 and each i, the other n−1 forms have the same property for r−1 (each of their (n−1)−(r−1)+1 = n−r+1-subsets spans), so their (r−1)-fold products span all forms of degree r−1. Multiplying by ℓ_i gives ℓ_i·Sym^{r−1} ⊆ I_r for every i, and since the ℓ_i span, Sym^r ⊆ I_r. (> d) Take x with ℓ(x) a codeword of weight d. Every product of d+1 distinct forms vanishes at x, while a linear form λ with λ(x) ≠ 0 gives λ^{d+1}(x) ≠ 0. So λ^{d+1} ∈ m^{d+1} \ I_{d+1}. ∎

The proof is elementary, and the equivalence I_r = m^r ⟺ r ≤ d holds over every field. Its reading as a statement about J_r needs K infinite. Lean: `foldIdeal_eq_pow_iff` (any field) and, through `obstruction_point`, `obstruction_point_threshold` (infinite fields).

**F2 (tensor threshold law for points).** For linear codes C_1, C_2 with distances d_1, d_2, the tensor code C_1 ⊗ C_2 has distance d_1 d_2 (classical; MacWilliams–Sloane, Ch. 18). By F1 the saturation threshold of a point is multiplicative:

    P_*(C_1 ⊗ C_2) = P_*(C_1) · P_*(C_2).

This is a consequence of known facts, not a new theorem; what it adds is the reading in layer 5. Lean: `tensor_minDist` (the product-code distance, proved, not assumed) and `tensor_point_threshold`.

**F3 (Geometry Before Coherence).** For C_L = [3,2,2]^⊗L, Section D shows d = 2^L. By F2 the certificate filtration of a point saturates exactly through r = 2^L over an infinite field K ⊇ F_2: J_r = m^r for r ≤ 2^L and J_{2^L+1} ≠ m^{2^L+1}. Lean: `cL_minDist` (over every field) and `cL_point_threshold` (over infinite fields). *Geometry Before Coherence* (doi:10.5281/zenodo.24706943) proves, for L ≥ 2, that every equal-amplitude coherent state on C_L is determined among all density matrices by marginals of order 2^L and no lower. So for L ≥ 2 the edit threshold of layer 5 and the quantum determination order agree on C_L. At L = 1 they differ: the threshold is 2, while every phase state on [3,2,2] needs order 3 (Branch to Find, table of phase-memory orders; GoS, exact law).

GoS explains when this happens. On a binary reached code (intersecting codes are reached) whose nonzero coordinates do not carry [3,2,2], every phase state is determined exactly at the certificate threshold if and only if σ = d, that is, if and only if C is spanned by its minimum-weight words (GoS, certificate–measurement correspondence; written deduction from its exact law and Tohăneanu's theorem). For C_L both hypotheses are Lean statements here: `cL_intersecting` and `cL_minSpan`. So F3 for L ≥ 2 is an instance of that criterion, and [3,2,2] is its one exception. Section C governs a different question, the determination of all code-space mixed states, which F5 settles for C_L.

**F4 (Branch to Find, Magic to Hide).** Its iterated seven-share encoding (doi:10.5281/zenodo.25079019) transports risk profiles and marginal orders by 3^L. It is a coset concatenation (inner code the simplex code [7,3,4], coset representative the all-ones word), whose minimum distance is min(d(R), δ·d(A)) with δ the weight of the coset. It is not the product of the two distances. For this encoding the point certificate threshold stays 4 at every level L, while σ and h_D grow by 3^L and every phase state needs order at least 3^L·σ(A) (GoS, coset concatenation; written proof, checked on 3,000 random cases). So the certificate layer does not transport by 3^L here: concatenation separates the certificate threshold from the determination order, while tensor products multiply both. A profile-level transport law for J_• under concatenation is still open.

**F5 (full code-space determination of C_L).** Sections C and D determine the order at which local marginals fix every code-space state of C_L, with the support known. For an intersecting code with a nonzero word of weight ≤ k, the locality ball is W_k × C* (`ball_eq_of_intersecting`). So every Weyl label has cost ≤ k exactly when every codeword has weight ≤ k, that is, when k is at least the maximum weight. The maximum weight of C_L is 2·3^(L−1), and it is attained (`cL_weight_le`, `cL_weight_attained`). Hence every code-space state is determined by its k-body marginals for k ≥ 2·3^(L−1) (`determined_of_ball_eq_univ`). For k < 2·3^(L−1), every state ρ ≥ δ·1 has a different state with the same k-local expectations (`indistinguishable_of_not_mem_ball`). Each step is a Lean statement; their combination is written here. This is the full-code-space order 2·3^(L−1) of *Geometry Before Coherence*, whose proof also certifies the support among all density matrices. That support step is not part of Section C.

### G. What failed (tensor law beyond points), and what explains it

The natural next case is a linear subspace W ⊆ K^k of parameters with a linear code; a tensor law for such W would extend F2. Exact computations over Q (Singular, random integer codes with k ∈ {2,3}, n ≤ 6) show that the saturation threshold of W has no simple formula of the two expected kinds:

- **Relative distance.** The threshold is not d_rel = min{wt Φ(x) : x ∉ W}: it differs in 6 of 25 cases. Example: forms x_1−2x_2, −2x_1−2x_2, −2x_2, 2x_1−2x_2 and W = {x_1 = 0} have d_rel = 3, but J_3 ≠ (x_1^3); the obstruction is non-reduced, since within two edits no point of Φ(K^2) outside Φ(W) is reached.
- **Disjoint supports.** J_r always contains the products λ_1⋯λ_r with λ_i ∈ I(W)_1 expressible through pairwise disjoint coordinate sets, but J_r is strictly larger in 9 of 30 cases, and for hyperplanes the threshold can exceed the packing number of such sets (1 of 13 hyperplane cases; it matched in the other 12).

So a tensor law for parameter sets beyond points needs a new invariant of non-reduced type first. No such law is claimed.

**The invariant (RCPP).** For a linear parameter subspace W and any linear code over an infinite field, J_r(W) = I(W)^r fails in exactly two ways. Above the relative distance (r > d_rel) the failure comes from collisions. At or below it, the failure is a nonreduced defect, which in characteristic 0 is dual to a space O_r of degree-r moment tensors. Hence τ(W) = max{r ≤ d_rel(W) : O_r = 0} (RCPP, defect decomposition). The d_rel mismatches above are nonreduced defects: in the example, within two edits no point outside Φ(W) is reached, yet O_3 ≠ 0. RCPP's primal and dual checkers agree with Singular in 191 of 191 code–order pairs on 55 codes, and the gap d_rel − τ is unbounded. Status at the source: the collision part is in Lean; the degree-r criterion is in Lean with the inclusion J_r ⊆ I(W)^r as a hypothesis; the dual form is written. RCPP also proves that the certified series is multiplicative under block products, the subspace analogue of F2 for block encodings. A tensor law for nonreduced defects under tensor products of codes remains open (GoS defect table), and nonlinear parameter sets are not covered.

Replay (in `tensor/`): `python3 -I scripts/subspace_threshold.py "$(cat CL2_generator.json)" '[]' 5` (C_2: thresholds through 4, fails at 5; output `out_CL2_point.txt`); `python3 -I scripts/search_subspace.py 1 25` (`out_search1.jsonl`); `python3 -I scripts/packing.py 7 30` (`out_packing7.jsonl`).


## Portfolio transfers — updated

The v1 list of thirteen records stands, with these additions:

- **Branch to Find, Magic to Hide v2.2** (11 December 2026, doi:10.5281/zenodo.25079019) — continuous selection versus questionnaires; exact stabilizer and phase orders of code states; 3^L transport (F4).
- **The Calculus of Structure** (23 December 2026, doi:10.5281/zenodo.25568388) — the certificate layer (E).
- **You Are Living in a Computer Simulation: A Mathematical Theory of Global Self-Projection** (7 December 2026, doi:10.5281/zenodo.24917114, as cited in the bibliography of Branch to Find) — missing from the repository's registry used for v2.0.
- **Effective Finite Structural Classification** (DOI to be confirmed; the Flagship review gives zenodo.25438789, which is not in the repository's registry) — missing from the registry used for v2.0.
- **Real Conditions, Possibilities, and Probabilities** and **The Geometry of Statistics** (in preparation) — the companions described above.

Fit of each record to the certificate layer, closest first: Geometry Before Coherence (F3), Branch to Find (F4), Nonadaptive Classical Simulation of Tensor-Character Oracles (tensor codes; needs a tensor law beyond points, G), Staged Wyner Simulation and Tensor-Code Representation Obstructions (same route), Exact Adaptive Phase Retrieval over Finite Fields (finite fields, where Thms 5.1 and 6.9 of E need infinite ones), Beyond Common Information (additive collision loci, not coordinate edits). No bridge to edit ideals is proposed for the other nine.

## Prior formalization check

- **Our packages.** The d3lefts repository (commit 1b93b39, 765 Lean files) has no formalization of Sections A–D or F; the rank-ball note's kernel-checked row-subspace intersection bound (PR #977) is a different statement. The Calculus package supplies `obstruction_point` (Prop 2.6), which F1 reuses.
- **Mathlib** (`fc4f59e5`) has Hamming distance and norm (`Mathlib/InformationTheory/Hamming.lean`) but no linear codes, product codes, fold-product ideals or compressed-operator algebras.
- **Other Lean work.** A web search found Lean developments of quantum information (Lean-QuantumInfo, Lean-QIT, Lean-Quantum), of q-ary covering codes and of the quantum Singleton bound, and none of the statements here. The search was not exhaustive.

## Certification ledger

Lean package: `NIGHTFALL_flagship_unification_lean_2026-12-23_v2.zip`, SHA-256 `c4d2d6e80a9d8c00b73528e12e27b55f906eaf859e610e1d04414ca1164e56ab`. It contains the published Calculus package unchanged and eleven new modules (crosswalk in its `README_FLAGSHIP.md`). `bash verify_flagship.sh`: 253 declarations on the standard axioms only (propext, Classical.choice, Quot.sound), 16 negative controls rejected; `bash verify_calculus.sh`: 300 and 23, unchanged. Both pass in a clean replay from the ZIP. No classical result is assumed by the new modules. Conventions: equal S-marginals are taken in dual form (equal expectations of every operator on S); Shannon entropy is defined in the package as the sum of −p log p, since Mathlib has none; the C_L statements of D are over 𝔽₂.

| Claim | Status | Lean |
|---|---|---|
| E (the Calculus) | Lean | see Section E |
| F1 | Lean | `foldIdeal_eq_pow_iff`, `obstruction_point_threshold` |
| F2 and the product-code distance | Lean | `tensor_minDist`, `tensor_point_threshold` |
| F3 (distance of C_L, any field; threshold of C_L, infinite fields) | Lean | `cL_minDist`, `cL_point_threshold` |
| F3 (equality with the coherent determination order for L ≥ 2) | comparison with the published statement of *Geometry Before Coherence*; the general criterion is GoS's written deduction, and its code-side hypotheses for C_L are Lean | `cL_intersecting`, `cL_minSpan` |
| F4 (seven-share encoding: certificate threshold stays 4) | written proof with checker, in GoS | — |
| F5 (code-space determination of C_L at 2·3^(L−1)) | each step Lean; the combination written | `ball_eq_of_intersecting`, `cL_weight_le`, `cL_weight_attained`, `determined_of_ball_eq_univ`, `indistinguishable_of_not_mem_ball` |
| G (negative findings) | exact Singular computations | — |
| G (explanation for linear subspaces) | in RCPP: collision part Lean, degree-r criterion Lean with one inclusion as hypothesis, dual form written; 191/191 checker agreement | — |
| A: common functions of complement views = functions of components | Lean | `common_part_iff` |
| A: generated algebra = direct sum of full matrix algebras of components (k ≥ 1) | Lean | `adjoin_compressed_eq_blockDiag` |
| A: center = functions of the component label | Lean | `mem_center_blockDiag_iff` |
| A: component-wise phase twists keep every k-local expectation; marginals are not complete (Bell pair) | Lean | `twist_expect_eq`, `bell_same_marginals`, `bell_ne` |
| A: seed entropy ≥ entropy of the component label | Lean | `seed_entropy_ge`, `entropy_map_le` |
| B: components are cosets of V_k; number of components q^(r−A_k) | Lean | `linear_component_iff`, `card_components` |
| B: parallel generation: support of a block-independent law in one coset of ⊕C(B), size ≤ 2^(ΣdimC(B)); cosets attain it; fibres x + C(B) | Lean (counting form) | `card_rect_le`, `blockSum_coset_hybrid`, `card_blockSum`, `card_fiber`, `entropy_le_log_card` |
| B: the same as entropies, I(X;W) = r − P_k and the dual total correlation | counting form in Lean; the passage to Shannon quantities (uniform law, chain rule, minimum over W) is not | — |
| B: character states: equal k-marginals iff characters agree on V_k; orthogonality | Lean | `charState_same_marginals_iff`, `agree_low_iff_agree_lowSpan`, `charState_orthogonal` |
| B: C_L intersecting, minimum words span, A_d = 2^L, P_d = 1, gap 2^L − 1 | Lean | `cL_intersecting`, `cL_minSpan`, `cL_finrank`, `cL_packing`, `cL_packing_attained` |
| C: Weyl product, Hilbert–Schmidt orthogonality, linear independence | Lean | `weyl_mul`, `trace_weyl`, `weyl_linearIndependent` |
| C: span of compressed k-local operators = span of Weyl operators of cost ≤ k; R_k = #B_k | Lean | `span_compressed_eq`, `observable_rank` |
| C: determination iff every cost ≤ k; otherwise every state ρ ≥ δ·1 has an indistinguishable perturbation | Lean | `determined_of_ball_eq_univ`, `indistinguishable_of_not_mem_ball`, `maximally_mixed_indistinguishable` |
| C: real dimension of the Hermitian part and kernel dimension 4^r − R_k | not in Lean (rank–nullity from the rows above) | — |
| C: support-rank identity dim C(S) = r − \|S^c\| + dim C^⊥(S^c) | classical shortening–puncturing duality, not in Lean | — |
| D: dim A_k = \|C\|\|V_k\| | Lean | `dim_blockAlgebra` |
| D: dim L_k^(t) = \|tB_k\| | Lean | `filtration_rank`, `filtration_mono` |
| D: intersecting codes: B_k = W_k × C*, R_k = \|C\|\|W_k\|, dim L_k^(t) = \|C\|\|tW_k\|, Δ_k ≤ A_k − P_k | Lean | `ball_eq_of_intersecting`, `rank_intersecting`, `filtration_rank_intersecting`, `compositional_gap_le` |
| D: C_L minimum words = 3^L nonzero rank-one tensors; maximum weight 2·3^(L−1) | Lean | `cL_minWord_iff`, `card_minWords`, `cL_weight_le`, `cL_weight_attained` |
| D: C_L dim A_d = M², R_d = M(1+3^L), dim L_d^(t) = M·#{rank ≤ t} | Lean | `cL_dims`, `cL_filtration_rank` |
| D: move budget = tensor rank; counting bounds; slicing bound 2^(L−1) | Lean | `cL_movePath_iff`, `card_rankLE_le`, `complete_generation_bound`, `fraction_rankLE_le`, `rankLE_slice` |
| D: tensor-rank histograms for L ≤ 4 | finite computation, reproduced by `tensor/rank_histogram.py` (matches the v1.3 table) | — |

The note is certified at the manuscript level for the rows marked Lean. The rows not in Lean are named above. Rows resting on RCPP or GoS cite their 23 December drafts and keep the status those drafts give.

## Next steps

1. Lean for the remaining steps: the passage from the counting form of B to Shannon quantities, and the Hermitian real-dimension remark of C.
2. Section G is answered for linear parameter subspaces (RCPP). Open: nonlinear parameter sets, and the behaviour of nonreduced defects under tensor products of codes.
3. F4 is answered for the seven-share encoding (GoS). Open: a profile-level transport law for J_• under concatenation.
4. A single Lean theorem for F5 joining `ball_eq_of_intersecting`, `cL_weight_attained` and the determination statements, and a support certificate so that it covers all density matrices.

---

## Sections A–D (carried over unchanged from v1.3)

### A. Finite-support common part / center theorem (author-side proof)

Let Omega be a nonempty finite subset of a finite product alphabet, with law of full support on Omega. Fix k>=1. Join x,y if they differ on at most k coordinates. Let K(x) be the connected component label. The sigma algebra common to all complement views x_{S^c}, |S|<=k, equals sigma(K): every common deterministic function is constant on each edge and hence each component; conversely each fiber of a complement view lies in a single component.

On H=span{|x>:x in Omega}, compress all operators supported on at most k sites by the diagonal support projector P. Let A be the unital complex *-algebra generated by these compressions. A is contained in the direct sum of full matrix algebras of components, since each generator has no entries between distinct components. Single-site diagonal projectors generate each rank-one diagonal E_xx by multiplication. For an edge x,y supported on S, the compressed local matrix unit on S has nonzero xy entry; multiplying by E_xx and E_yy gives E_xy. Matrix-unit multiplication along paths yields every E_xy inside a component. Thus A is exactly the direct sum of M_|D|(C) over components D, and its center consists of the functions of K. This is a finite support statement, not an infinite-dimensional ISP theorem.

Every generator that starts inside Omega and moves only within Omega by changes to <=k coordinates preserves K. If the initial state is a deterministic function of the initial seed, its seed entropy is >=H(K) for exact generation. Equality is attainable with seed K, deterministic initial representative, free fresh randomness and unrestricted internal computation: draw a target from the component conditional law and follow a path to it. This measures initial shared seed entropy only, not randomness, query count, runtime, communication or depth. If arbitrary random initial states are free the lower bound does not apply.

A component-wise phase twist commutes with every compressed k-local operator, so coherent states differing only by such twists have identical k-site marginals. Do NOT infer completeness of direct marginals from algebra generation. Full cube at k=1 has one component but Bell states have identical single-site marginals. The converse for linear-code character states is below.

### B. Linear-code exact overlap identities (author-side proof)

Let C<=F_2^n, dimension r, uniform X; C(S)=codewords supported in S. V_k=span of C(S) for |S|<=k; A_k=dim V_k. Let P_k=max over partitions into blocks B of size <=k of sum dim C(B). Components are cosets of V_k; H(K)=r-A_k. For parallel generation conditional on W, allow a partition depending on W=w; conditional independence and support imply a rectangular support in a coset of the direct sum of C(B). Thus H(X|W=w)<=P_k. Choose a maximizing partition and uniform coset label to attain I(X;W)=r-P_k. For a fixed partition the same expression equals dual total correlation H(X)-sum H(X_B|X_{B^c}).

Character states |psi_chi> = |C|^{-1/2} sum_c chi(c)|c> have equal k-marginals iff characters agree on V_k: expansion of a marginal only retains differences g supported on S, and expectation of X^g recovers chi(g). Indistinguishability classes have 2^(r-A_k) orthogonal character states. Consequently r-A_k = complement common information = sequential seed = invisible character-phase bits, and parallel Wyner cost minus this common part = A_k-P_k. For C_L=[3,2,2]^tensor L, minimum-weight pure tensors span, and code is intersecting by induction: each word has three slices a,b,a+b, at least two nonzero; two words share a nonzero slice and inductive support intersection. Minimum distance d=2^L by same recursion. At k=d, A_k=2^L, P_k=1, giving exact gap 2^L-1. No claim of query-depth equality.

### C. Exact local observable-rank hierarchy (new author-side extension)

For each coordinate i let ell_i in C* be evaluation at i. For g in C, lambda in C*, let T_(g,lambda)|c> = (-1)^lambda(c)|c+g>. The |C|^2 matrices are a complex Hilbert-Schmidt orthogonal basis: unequal g have disjoint matrix diagonals; equal g and unequal lambda sum to zero by character orthogonality. Define
    cost(g,lambda)=min{|S|: supp(g) subset S, lambda in span{ell_i:i in S}}.
For each S, compress the physical Pauli basis X^u Z^v on S. Compression vanishes if u notin C, else is T_(u, sum_i v_i ell_i); conversely every pair admitted by S is such a compressed Pauli. Hence the complex linear span of directly observable k-local operators has dimension
    R_k = #{(g,lambda): cost(g,lambda)<=k}.
This yields the exact real dimension of the identifiable Hermitian operator subspace, with kernel dimension 4^r-R_k, since the span is adjoint-closed. Full code-space mixed-state determination requires and suffices that k>=max cost(g,lambda). If a nonzero traceless Hermitian kernel remains, small positive and negative perturbations of the maximally mixed code-space state are indistinguishable. For an individual full-rank code-space state the same argument applies with perturbations below its minimum eigenvalue. This model assumes known support; outside-code determination needs a separate support certificate.

The g=0 row is the diagonal Fourier observation filtration, closely related to Tensor Character; the lambda=0 column recovers the low-weight move span from B. The noncommuting products recover algebra A but their direct cost need not be k. The support-rank identity dim C(S)=r-|S^c|+dim C^perp(S^c) connects primal shortening to ASR dual rank; it does not give a new simulation bound without controlling spectral collision and query charges.
### D. Compositional observable filtration (author-side proof)

For 1<=k<=n, a linear code C has local-move components equal to cosets of V_k. Hence dim A_k = |C| |V_k|, with |C|/|V_k| equal-size matrix blocks. Write L_k for the direct compressed local observable linear span of C. Define L_k^(t) as the complex span of products of at most t members of L_k, including the identity. For Weyl basis pairs (g,lambda) in the direct locality ball B_k from C above, multiplication is T_(g,lambda) T_(h,mu)=(-1)^lambda(h) T_(g+h,lambda+mu). Thus dim L_k^(t)=|t B_k|, with t B_k the t-fold sumset in C x C*, and the zero pair permits padding. For t=0 dimension is 1. This follows by expansion and Weyl linear independence, not by implementing those products as physical circuits. The algebra is spanned by all such products. Define the algebraic compositional gap Delta_k=log2(dim A_k/R_k). It measures a logarithmic dimension ratio, not a Shannon information rate or gate count.

If C is intersecting (any two nonzero supports intersect) with distance d, every nonzero g has support that is an information set in the sense that coordinate restriction is injective (not necessarily of minimum size); its evaluations span C*. For k>=d, all dual characters are accessible even at g=0 by choosing the support of a minimum-weight word. Thus B_k = W_k x C*, W_k={g:wt(g)<=k}, and
    R_k=|C| |W_k|; dim L_k^(t)=|C| |t W_k| (t>=1).
In particular Delta_k=A_k-log2|W_k| <= A_k-P_k, since a maximizing disjoint partition gives a direct sum of shortened codes, but intersecting support forces at most one block to contribute; its 2^P_k words are in W_k. No such reduction is asserted for general nonintersecting codes.

For C_L=[3,2,2]^tensor L, use n=3^L, r=d=2^L, M=2^r. A minimum-weight word consists recursively of two equal nonzero minimum-weight slices and a zero slice: if all three slices were nonzero its weight would be at least 3*2^(L-1)>d. Conversely these configurations all attain d. Therefore the 3^L minimum-weight words are exactly the nonzero rank-one tensors in coefficient space (F_2^2)^tensor L. The same recursion proves intersecting support (two nonzero words each have at least two nonzero slices; choose a common nonzero slice and induct) and the minimum words span. At k=d,
    dim A_d=M^2, R_d=M(1+3^L), Delta_d=2^L-log2(1+3^L).
The overlap generation gap is 2^L-1 bits, so Delta_d=(A_d-P_d)+1-log2(1+3^L). These two resource measures are related, not identical.
For t>=1,
    dim L_d^(t)=M * #{u in (F_2^2)^tensor L : tensor_rank_F2(u)<=t}.
This is the exact compositional rank filtration. For a fixed pair of codewords, the minimal number of d-local support-preserving moves is the tensor rank of their coefficient difference. In particular the least worst-case move budget to generate a uniform codeword exactly from a fixed deterministic initial state with free fresh randomness and unrestricted computation equals maximum tensor rank. The earlier zero initial-seed theorem does not mean zero move cost. From the count |t W_d| <= (1+3^L)^t, complete algebra generation and worst-case exact sequential generation need t >= ceil(2^L/log2(1+3^L)); the basis decomposition gives t<=2^L (slicing gives <=2^(L-1) for L>=1). Moreover at most 2^(-r/2) of uniform targets are within t moves whenever t<=r/(2 log2(1+3^L)). No physical query or gate lower bound follows without a separate reduction.

Exact author-side check: direct Segre label evaluation and independent recursive coefficient pure-tensor construction agree for L=1,2,3,4; shortest-path BFS gives tensor-rank histograms {0:1,1:3}, {0:1,1:9,2:6}, {0:1,1:27,2:162,3:66}, {0:1,1:81,2:2268,3:21744,4:37530,5:3888,6:24}. The same computation verifies minimum weight 2^L, exactly 3^L minimum words, maximum weight 2*3^(L-1), and enumerates 65,812 coefficient tensors total. Reproduce with check_compositional_observability.py (stdlib Python). The finite checks are not non-author proof review. The t-fold Weyl filtration still needs adversarial review and a comparison against both the existing flagship corpus and the July Cayley-graph work before novelty or submission.
