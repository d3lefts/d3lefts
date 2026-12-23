# FLAGSHIP_UNIFICATION v2: Lean sources (Sections A–D, F)

Built on the published Lean package of *The Calculus of Structure* (23 December 2026,
`NIGHTFALL_calculus_of_structure_lean_2026-12-23.zip`, SHA-256 cf022099…), whose files are included
unchanged. New files: `Nightfall/Flagship/{PointThreshold,Tensor,CommonPart,CenterAlgebra,Center,
Rectangle,Characters,CLStructure,Weyl,Filtration,CLRank}.lean`, `AuditFlagship.lean`,
`NegativeFlag1–16.lean`, `verify_flagship.sh`.

Replay: `bash verify_flagship.sh` (253 audited declarations, standard axioms only; 16 negative
controls rejected). `bash verify_calculus.sh` replays the base package (300 names, 23 controls).
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

No classical result is assumed for these files: the product-code distance bound is proved here.
Conventions: "equal S-marginals" is the dual form (equal expectations of every operator on S);
Shannon entropy is `entropy p = ∑ negMulLog (p x)` (Mathlib has none); C_L facts are over 𝔽₂.

## Crosswalk (FLAGSHIP_UNIFICATION_20261223.md)

| Claim | Lean declaration(s) | Module |
|---|---|---|
| F1: `r`-fold product ideal = 𝔪^r iff r ≤ d (any field) | `foldIdeal_eq_pow_iff`, `pow_le_foldIdeal`, `pow_not_le_foldIdeal` | PointThreshold |
| F1 in Calculus form: J_r({0}) = 𝔪^r iff r ≤ d (infinite field) | `obstruction_point_eq_pow_iff`, `obstruction_point_threshold`, `obstruction_zero_eq_foldIdeal` | PointThreshold |
| Product-code distance d(C₁⊗C₂) = d₁d₂ | `tensor_wt_ge`, `tensor_minDist` | Tensor |
| F2: tensor threshold law for points | `tensor_point_threshold` | Tensor |
| F3: d([3,2,2]^⊗L) = 2^L; J_r({0}) = 𝔪^r iff r ≤ 2^L | `g322_minDist`, `cL_minDist`, `cL_point_threshold` | Tensor |
| A: common part of complement views = functions of k-move components | `common_part_iff` | CommonPart |
| A: compressed k-local operators generate the block algebra of components (k ≥ 1) | `adjoin_compressed_eq_blockDiag` | CenterAlgebra |
| B: components of a linear code are the cosets of V_k | `linear_component_iff` | CommonPart |
| B: #components · q^(dim V_k) = q^(dim C) | `card_components` | CommonPart |
| A: center of the block algebra = diagonal functions constant on components | `mem_center_blockDiag_iff` | Center |
| A: a component-wise phase twist leaves every k-local expectation unchanged | `twist_expect_eq` | Center |
| A: equal 1-site marginals do not determine the state (Bell pair) | `bell_same_marginals`, `bell_ne` | Center |
| A: seed entropy ≥ entropy of the component label | `seed_entropy_ge`, `entropy_map_le` | Center |
| B: block-hybrid-closed sets lie in one coset of ⊕_B C(B), size ≤ ∏_B \|C(B)\| (H(X\|W=w) ≤ P_k) | `rect_sub_mem_blockSum`, `card_rect_le`, `entropy_le_log_card` | Rectangle |
| B: cosets of ⊕_B C(B) are hybrid-closed; \|⊕_B C(B)\| = ∏_B \|C(B)\| (attainment) | `blockSum_coset_hybrid`, `card_blockSum` | Rectangle |
| B: fibre {c ∈ C : c = x off B} = x + C(B) (dual total correlation) | `fiber_iff`, `card_fiber` | Rectangle |
| B: character states have equal k-marginals iff the characters agree on V_k; distinct ones are orthogonal | `charState_same_marginals_iff`, `agree_low_iff_agree_lowSpan`, `charState_orthogonal` | Characters |
| B: C_L intersecting, minimum words span (V_d = C, A_d = 2^L) | `cL_intersecting`, `cL_minSpan`, `cL_lowSpan_eq`, `cL_finrank` | CLStructure |
| B: P_d = 1 for C_L (packing bound and attainment; gap 2^L − 1) | `packing_le_one`, `packing_attained`, `cL_packing`, `cL_packing_attained` | CLStructure |
| C: Weyl product T(g,λ)T(h,μ) = (−1)^λ(h) T(g+h,λ+μ) | `weyl_mul` | Weyl |
| C: Hilbert–Schmidt orthogonality and linear independence of the \|C\|² operators | `trace_weyl`, `weyl_linearIndependent` | Weyl |
| C: span of compressed k-local operators = span of Weyl operators with cost ≤ k; R_k = #B_k | `span_compressed_eq`, `observable_rank` | Weyl |
| C: all costs ≤ k ⇒ k-local expectations determine every code-space matrix | `determined_of_ball_eq_univ` | Weyl |
| C: some cost > k ⇒ every state ρ ≥ δ·1 (δ > 0) has a different state with equal trace and k-local expectations | `indistinguishable_of_not_mem_ball`, `maximally_mixed_indistinguishable` | Weyl |
| D: dim A_k = \|C\|·\|V_k\| | `finrank_blockDiag`, `dim_blockAlgebra`, `dim_blockAlgebra_pow` | Filtration |
| D: dim L_k^(t) = \|t B_k\|, L_k^s ≤ L_k^t for s ≤ t | `filtration_rank`, `span_weyl_sumSet`, `filtration_mono` | Filtration |
| D: intersecting code with a word of weight ≤ k: B_k = W_k × C*, R_k = \|C\|\|W_k\|, dim L_k^(t) = \|C\|\|t W_k\| (t ≥ 1) | `ball_eq_of_intersecting`, `rank_intersecting`, `filtration_rank_intersecting` | Filtration |
| D: 2^P ≤ \|W_k\| and Δ_k = log₂(dim A_k/R_k) ≤ A_k − P | `pow_packing_le_card`, `compositional_gap_le` | Filtration |
| D: C_L minimum words = nonzero rank-one tensors; 3^L of them | `cL_minWord_iff`, `pureT_injective`, `card_pureSet`, `card_minWords` | CLRank |
| D: C_{L+1} maximum weight 2·3^L, attained | `cL_weight_le`, `cL_weight_attained` | CLRank |
| D: C_L: dim A_d = M², R_d = M(1+3^L), dim L_d^(t) = M·#{rank ≤ t} (t ≥ 1) | `cL_dims`, `cL_filtration_rank` | CLRank |
| D: t moves of size ≤ k join c, c' iff c'−c ∈ t W_k; for C_L iff rank(x'−x) ≤ t | `movePath_iff`, `cL_movePath_iff` | CLRank |
| D: #{rank ≤ t} ≤ (1+3^L)^t; complete generation needs 2^(2^L) ≤ (1+3^L)^t; fraction ≤ 2^(−2^L/2) when 2t·log₂(1+3^L) ≤ 2^L | `card_rankLE_le`, `complete_generation_bound`, `fraction_rankLE_le` | CLRank |
| D: every tensor of C_{L+1} has rank ≤ 2^L (slicing) | `rankLE_slice` | CLRank |

Not in Lean: the passage from these counts to Shannon quantities (entropy of a uniform law is the log
of its support; chain rule; the Wyner minimisation over all W), the real dimension of the Hermitian
part of L_k, the support-rank identity dim C(S) = r − |S^c| + dim C^⊥(S^c) (classical
shortening–puncturing duality), and the tensor-rank histograms for L ≤ 4 (computed by
`tensor/rank_histogram.py` in the note's folder).

AI assistance: written with Claude (Anthropic); the Lean kernel is the checker.

## Licence

© 2026 Devin J. Wright (NIGHTFALL Research). CC BY-NC-SA 4.0 (`LICENSE`). Mathlib keeps its own
Apache 2.0 licence.
