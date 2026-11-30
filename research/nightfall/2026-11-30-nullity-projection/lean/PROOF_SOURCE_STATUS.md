# Binary-character observability v1 — source-only proof checkpoint

Date 2026-11-30. Author-requested stage: write Lean source before peer review; do NOT compile or dispatch E2E until authorized after peer review.

Frozen manuscript identification: NIGHTFALL_Binary_Character_Observability_v1.pdf SHA256 347e6d26a8aeca5d605f1d33795f8af37aec98c6c002631bad25ce444d003669; main.tex SHA256 151f48b9e639c7c0b0b7c4d762c60705a4ca4e9c563836221dcfccfcd012e2ff. No manuscript modification. Pinned Lean and Mathlib unchanged.

**Status: principal theorem proof scripts drafted, not elaborated or kernel checked; remaining scope bridges below.** Main.lean now imports MixedAmplitude.lean, the terminal of the drafted chain. No new Lean runs were initiated. This checkpoint is not an E2E receipt, and Statements.lean is not an approved declaration freeze. A tactic script is not proof evidence until elaboration succeeds; library names, typeclass instances, tactic failures and mathematical omissions must be repaired on the authorized replay. No new mathematical axiom or proof placeholder is intended.

## Coverage by result

| Manuscript | Draft source / named terminal | Outstanding source obligations |
|---|---|---|
| Thm 2.1 / §3 | Nullity, Projection, CharacterMoments, Norm, ProjectionBound: universal_projection | Explicit low-degree distinct/nonzero identity and affine translate corollary; complex realification instantiated for amplitude output |
| Lemma 4.1 | AnchoredGeometry, AnchoredCircuit: actual anchored rank/locality | Elaborate exact imported rank and connectivity bridges; no claim of replay |
| Thm 2.2 | AnchoredCover, SharpCount, SplitLower, TerminalConsequences: tensor_upper_terminal, tensor_lower_terminal, tensor_fiber_depth | Exact lower binomial implies asymptotic lower comparison; verify restricted-label identification |
| Lemma 5.1 | RootBridge: scalar_root_unconditional, using exact recovered v2.1 RootInfluence | Check coefficient/sign correspondence by elaboration |
| Lemma 5.2 | Truncation: exists_top_set, top_tail | Elaborate |
| Thm 2.3 | RootBridge, HilbertObservation, PhysicalQuantum, TerminalConsequences: scalar_observation, scalar_at_risk, secret_markov, degree_zero_no_reads, bound_zero_no_reads | Elaborate and verify original-coordinate dependence; clipped scalar probability terminal drafted |
| Thm 6.1 | GaussianRank, HilbertRoot, HilbertObservation: gamma identity via Gaussian radial/coordinate integrals, hilbert_root_sum, sphereA_inv_sq_bound, hilbert_rank_observation; zero cases in TerminalConsequences | Full general-rank risk ceiling and full-read wrapper; lower comparison for a(r)^(-2); exact covariance-tail interpretation for leading eigenspace |
| Cor. 6.2 | PhysicalQuantum, TerminalConsequences: actual coherent path/Born expansion, physical_scalar_simulation, physical_ensemble_simulation | Arbitrary mixed density operator/purification representation bridge (finite ensemble covered); explicit tensor-depth budget substitution and T=0 wrapper |
| Cor. 6.3 | AmplitudeSimulation, MixedAmplitude: physical_amplitude_poly, amplitude_at_risk, effect_sqrt_rank, physical_finite_rank_simulation, ensemble_amplitude_simulation; complement_bad_eq | Connect finite-rank mixed density spectral/HS representation to finite ensemble; complement Born identity for normalized unitary circuit; rank-zero effect and explicit tensor-depth budget substitution |
| Cor. 7.1 | TransferAssembly: pushLaw, characterLaw_risk, bounded_observation_at_budget, transfer_at_risk (same estimator, three bounds) | TV positive-excess = event-supremum identity; supremum discrepancy identification and d=0 wrapper |
| §7 comparisons | Earlier sources and claims cited in manuscript | High-dual-distance K=1 identity; prior bounded-arity and Wyner results retain their original scope/receipts |

## Source reuse and construction decisions

- 25 exact existing source blobs were recovered from the parallel Tensor v2.1 development checkpoint bcaf1f1d76775bdd65e0652a9b504e4f144717e0. Includes RootInfluence/RootAvg, CubeModels and AaronsonAmbainis analytic dependencies; Geometry/SourceGeometry/Connectivity/ActualFiber/FiberCount and circuit partition dependencies; AllOrderQuantumPath, AllOrderQuantumForm, QuantumFormDefs, Selector and QuantumDegree. Their reuse is source recovery, not a claim that their earlier receipts certify this new manuscript.
- New proof bridge modules include RootBridge, AnchoredGeometry, AnchoredCircuit, SplitLower, AnchoredCover, SharpCount, GaussianRank, HilbertRoot, HilbertObservation, PhysicalQuantum, AmplitudeSimulation, TransferAssembly, TerminalConsequences and MixedAmplitude.
- The rank proof uses partial tensor supports on a common domain to avoid site-permutation transports. The sharp lower bound uses disjoint split-site cells. GaussianRank derives the same manuscript Gamma ratio through radial and coordinate Gaussian integrals rather than introducing a spherical integral hypothesis. Finite mixed amplitude uses a Hilbert direct sum with square-root weights, retaining the rank multiplier and one selected coordinate set.
- Previous exact source checkpoint 78c5766bb44d714e140690c7ea4b2e463d487c74 is preserved in Git history. No toolchain changes, new workflows, or local compiler installations. No publication action.

## Next actions

Finish the explicit remaining scope bridges above; review the exact statement mapping with the manuscript; after peer review and authorization, elaborate the single imported source chain and repair actual diagnostics before claiming coverage. Only successful exact-manuscript kernel replay with permitted axioms establishes E2E certification.
