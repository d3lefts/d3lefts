# FLAGSHIP_UNIFICATION v2: Lean sources (Sections A, B, F)

Built on the published Lean package of *The Calculus of Structure* (23 December 2026,
`NIGHTFALL_calculus_of_structure_lean_2026-12-23.zip`, SHA-256 cf022099…), whose files are included
unchanged. New files: `Nightfall/Flagship/{PointThreshold,Tensor,CommonPart,CenterAlgebra}.lean`,
`AuditFlagship.lean`, `NegativeFlag1–8.lean`, `verify_flagship.sh`.

Replay: `bash verify_flagship.sh` (36 audited declarations, standard axioms only; 8 negative
controls rejected). `bash verify_calculus.sh` replays the base package (300 names, 23 controls).
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

No classical result is assumed for these files: the product-code distance bound is proved here.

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

AI assistance: written with Claude (Anthropic); the Lean kernel is the checker.

## Licence

© 2026 Devin J. Wright (NIGHTFALL Research). CC BY-NC-SA 4.0 (`LICENSE`). Mathlib keeps its own
Apache 2.0 licence.
