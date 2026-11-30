# Binary-character observability v1 — source-only proof checkpoint

Date 2026-11-30. Author-requested stage: write Lean source before peer review; do NOT compile or dispatch E2E until authorized after peer review.

Frozen manuscript identification: NIGHTFALL_Binary_Character_Observability_v1.pdf SHA256 347e6d26a8aeca5d605f1d33795f8af37aec98c6c002631bad25ce444d003669; main.tex SHA256 151f48b9e639c7c0b0b7c4d762c60705a4ca4e9c563836221dcfccfcd012e2ff. No manuscript modification. Pinned repository Lean v4.36.0-rc2 and Mathlib 9d581dfff2e41de989072ea63abf3daf69311520 unchanged.

**Status: incomplete, unelaborated Lean proof drafts, not a completed formalization or any kernel receipt.** 13 Lean files (2,118 source lines, 128 theorem declarations with proof scripts) read back from head a96cca24e96814f329e8dc2220bb4fd2fda5f914. No line-start sorry/admit/axiom declarations found in these files. Conditional bridges remain explicitly conditional. Draft scripts may need typeclass, lemma-name, tactic, or mathematical repairs at first authorized elaboration. No new local or remote Lean compilation was initiated. Main.lean imports the entire current draft chain; it is NOT a manuscript-e2e endpoint. Statements.lean is a proposed exact model, not a peer-reviewed or approved statement freeze.

## Coverage by manuscript result

| Manuscript | Source written | Remaining actual proof work |
|---|---|---|
| Thm 2.1 / §3 | Statements, Nullity, Projection, CharacterMoments, Norm, ProjectionBound; retained↔kernel, power count, exact source moments and product, convexity/degree/idempotence, Chebyshev and Hilbert norm; universal_projection proof script | Elaborate and repair scripts after review; explicit primitive iff linear independence bridge, small-degree distinct/nonzero identity, affine conjugation and complex-realification corollaries |
| Lemma 4.1 | TensorLocality: actual binary factor coordinates, append independent, compare expansions, matching factor, prefix increment and union arithmetic | Extract spanning prefix basis, prove equal-rank splitting in full connected family and reordering/reshaping |
| Thm 2.2 | Exact TensorUpperClaim/TensorLowerClaim targets and anchored counting bridges | Assemble circuit partition + rank proof, encode reference partitions/extra sites and eligible rows, construct all split-site lower witnesses, prove asymptotic and restricted-label identity. No claimed unconditional terminal |
| Lemma 5.1 | RootAnalytic: Chebyshev endpoint derivative estimates, fourth-moment arithmetic, L1/L2 last step, sum composition | Actual independent-cube flip interpolation, derivative sum, fourth-moment induction, weighted Cauchy-Schwarz and Fourier derivative identity; unconditional ScalarRootClaim remains missing |
| Lemma 5.2 | Truncation: exists_top_set and top_tail proof scripts | Elaboration only; no receipt |
| Thm 2.3 | Actual character Parseval/fiber estimate, original coordinate truncation, scalar_from_root including full-read branch | Discharge ScalarRootClaim, add ceiling/zero-budget exact guarantee and finite probability law bridge |
| Thm 6.1 | Vector projection and fiber estimate, orthogonal_residual, exact HilbertRankClaim | Spherical measure/Gamma identity, eigenvalue convexity, rank-root sum, covariance projection/mean estimator assembly; asymptotic rank bound |
| Cor. 6.2 / 6.3 | amplitude_clip, amplitude_clip_squared, finite Markov | Recover existing physical quantum-path and Born expansion modules, connect to the actual degree-T and degree-2T polynomials, pure/mixed finite rank and complement, instantiate tensor/Hilbert terminals |
| Cor. 7.1 | Shift: truncate_bounded, cube multiplication/loss_test, fixed_degree_shift; Consequences: clipping, domination and TV positive-mass bounds | Compose exact reference-law estimator, identify supremum discrepancy and event-supremum TV conventions, finish scalar root dependency |
| §7 comparative results | Prior proof sources below | Import only matching reviewed scope; do not claim new source or rerun older theorem without need |

## Recovered existing sources (do not rebuild unnecessarily)

- research/nightfall/formalization/structural_information/TensorSymmetricDifferenceXor.lean (blob e96886569955d646e2cdea35dc75c32253c803f6); TensorMinimalZeroCircuit.lean (da2590f72add9146e0f88136fb600a8f2d92ff98); TensorZeroCircuitDecomposition.lean (2fba680439f8f642f6056eac14612bbfa18e8d9d). Exact zero-circuit decomposition. TensorCircuitSupportBudget.lean (ad9a87f31f57b235f46fdbba6d5b3149f3c1dcae) is conditional site-budget arithmetic, not sharp tensor geometry.
- research/nightfall/all-order-tensor-physical-20261125/src/AllOrderTensorLocalization.lean (3b41e8824c1e3ae21e1ece127d2c4e1484fce065) has a different coarse varying-pattern bound. AllOrderFourier.lean (5de49ed7b55d81a6aced4c5ed860585014fc611b), AllOrderTruncation.lean (2847a94dfabee50c21eaaa0070907a602fc4d068), AllOrderQuantumForm.lean (56fa385f6419bdde56619be161330d0459872ec2) give actual character, truncation and physical Born ingredients. Their existing receipts are for the earlier distinct model; import/review exact correspondence rather than claim coverage by title.
- Pinned Mathlib Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Extremal.lean includes eval_iterate_derivative_le_of_forall_abs_le_one, used for extrapolation (k=0) and Markov endpoint (k=1). Mathlib rank-nullity, finite field card_eq_pow_finrank and finite linear independence used explicitly. No external mathematical result added as an axiom.
- Prior Paper VI and PR #1212/#1228 static representation theorem is quoted in the manuscript; retain original scope and receipts separately.

## Next source task

Close actual equal-rank tensor split and full scalar flip/moment induction first, then Hilbert/Gamma and physical source assembly. After independent manuscript review, finish the reviewed Statements mapping and one common source-only replay unit; only then dispatch the existing pinned GitHub runner with authorization. No new runner/workflow/manifest gate or local compiler installed.
