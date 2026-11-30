# Binary-character observability v1 — source-only proof checkpoint

Date 2026-11-30. Author-requested stage: write Lean source before independent manuscript review; no new compilation or E2E dispatch.

Frozen manuscript: NIGHTFALL_Binary_Character_Observability_v1.pdf SHA256 347e6d26a8aeca5d605f1d33795f8af37aec98c6c002631bad25ce444d003669; main.tex SHA256 151f48b9e639c7c0b0b7c4d762c60705a4ca4e9c563836221dcfccfcd012e2ff. Manuscript and pinned toolchain unchanged.

**Status: all previously enumerated principal and ancillary source obligations now have draft Lean proof scripts. NOT elaborated, kernel checked, independently reviewed, or certified.** The final source snapshot ae439c9686dd7fce3741e7d65069855de0415353 contains 61 Lean files. This continuation added nine new modules (86 theorem/lemma declarations with scripts, 1,737 source lines excluding Main.lean) and repaired five existing bridge modules. Readback of the nine modules and Main found no explicit line-start sorry/admit/axiom or by sorry/admit. This is a lexical check, not an axiom audit. A full 61-file readback in a single connector call exceeded its tool-call limit; no exhaustive import audit or successful elaboration is claimed.

## Manuscript-to-source coverage

| Manuscript result | Proof source / terminal |
|---|---|
| Thm 2.1 / §3 | Nullity, Projection, CharacterMoments, Norm, ProjectionBound: universal_projection; ExactScope: small_degree_projection, affine_projection; FinalEndpoints: layer_commute; Ancillary: cheb_two_upper, W_exp_square |
| Lemma 4.1 | AnchoredGeometry, AnchoredCircuit: actual_anchored_locality; Ancillary: circuit_rank_exact |
| Thm 2.2 | AnchoredCover, SharpCount, SplitLower, TerminalConsequences: tensor_upper_terminal, tensor_lower_terminal, tensor_fiber_depth; ManuscriptBridges: restricted_pure_labels, tensor_depth_lower_comparison |
| Intro / §4.3 | NegativeControl: dependent_four_fibers |
| Lemmas 5.1–5.2 | RootBridge: scalar_root_unconditional (recovered exact RootInfluence); Truncation: exists_top_set, top_tail |
| Thm 2.3 | scalar_observation, scalar_at_risk, secret_markov, degree_zero_no_reads, bound_zero_no_reads; CovarianceTerminal: depends_only_on, readEstimator_exact |
| Thm 6.1 | GaussianRank, HilbertRoot, HilbertObservation: hilbert_root_sum, sphereA_inv_sq_bound, hilbert_rank_observation; ExactScope: sphereA_inv_sq_lower; CovarianceTerminal: hilbert_at_risk, covariance_tail_eigenvalues; ManuscriptBridges: leading_covariance_observation, finite_coefficient_span; ManuscriptTerminals: rank_tensor_budget |
| Cor. 6.2 | PhysicalQuantum: pure and finite-ensemble polynomial expansion; OperatorState: arbitrary_mixed_simulation, zero_query_mixed; ManuscriptTerminals: tensor_mixed_scalar_terminal |
| Cor. 6.3 | AmplitudeSimulation: physical_finite_rank_simulation; MixedAmplitude: ensemble_amplitude_simulation; FiniteDensity: positive_sqrt, density_factorization, density_trace_factorization, finite_density_amplitude; ManuscriptTerminals: density_trace_pairing, tensor_finite_density_terminal, tensor_pure_amplitude_terminal, amplitude_covariance_observation; FinalEndpoints: zero_image_effect, pure_complement_acceptance, pure_complement_bad |
| Cor. 7.1 | TransferAssembly: characterLaw_risk, bounded_observation_at_budget, transfer_at_risk; ExactScope: tv_event_sup, discrepancy_is_bound; ManuscriptBridges: matched_loss_expect; FinalEndpoints: degree_zero_clipped_transfer |
| §7.2–7.3 | ExactScope: high_distance_K, project_high_distance; FinalEndpoints: high_distance_observation; Ancillary: span_reads_determine; ManuscriptBridges: source_fiber_card |
| Quoted bounded-arity, static Wyner and earlier representation comparisons | Earlier cited results retained in their original scope. No re-formalization of already established historical theorems is claimed or required by these new proof scripts. |

## Representation decisions and verification limits

- Arbitrary-workspace mixed-state scalar acceptance is written directly using a real-linear positive normalized functional on bounded operators. This avoids an unsupported finite-workspace assumption and the need to build a new general trace-class library. The source does not separately formalize the representation of every trace-class density as such a functional.
- Finite-rank mixed-state acceptance has a direct positive-square-root rank-k factorization and trace-pairing script on the actual density image, preserving the mk factor. Zero rank is treated as zero image, not a bare finrank=0 in a potentially infinite-dimensional space.
- The covariance argument uses a finite coefficient span, exact radial Gaussian scalarization, and a covariance eigenbasis on a finite-dimensional space. The finite-rank orthogonal projection terminal remains available directly in arbitrary real Hilbert spaces.
- Earlier 25 exact recovered modules were reused, not recertified. No compiler or workflow changes; no local Lean invocation, Actions dispatch, or release.
- All new scripts remain unelaborated. Mathlib API mismatches, typeclass inference failures, tactic failures and substantive proof defects may still exist. The source-writing pass cannot establish that there are no missing declarations or mathematical gaps. The next authorized step is pinned-toolchain elaboration, repair against actual diagnostics, and exact-manuscript independent review/axiom audit.

The entry point is Main.lean -> NegativeControl -> Ancillary -> FinalEndpoints -> ManuscriptTerminals -> ManuscriptBridges -> FiniteDensity -> OperatorState -> CovarianceTerminal -> ExactScope -> MixedAmplitude and the earlier proof chain.
