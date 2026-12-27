# Paper 3 v1.0 — source and review ledger

Date: 2026-11-24. Source repository: https://github.com/d3lefts/d3lefts .
Objective: assemble a self-contained manuscript on exact causal phase-retrieval counts, continuity, minimax error and detector orientation. Scope: universal deterministic squared-linear queries, sign-quotient recovery, exact observations except for the explicitly separate noisy model. No claim of novel topology, global historical priority, runtime efficiency, or peer review.

## Primary sources inspected

Git blob SHA-1 identities below refer to the repository files fetched during manuscript assembly or the immediately preceding publication-selection review. PR links preserve authorship and source history; these are not fresh Lean compilation receipts.

| Source (relative to repository root) | Git blob | Scope / PR |
|---|---|---|
| `research/nightfall/formalization/finite_field/InfiniteFieldTerminal.lean` | `ef10e69c79c0e6af109236a6dc90c163a2845bca` | [695](https://github.com/d3lefts/d3lefts/pull/695): exact infinite-field causal/fixed counts |
| `research/nightfall/formalization/finite_field/InfiniteFieldAdaptiveLower.lean` | `7d4c1f73c64e90bf06cef3347ae411ae2c80d595` | frozen-row causal lower bound |
| `research/nightfall/formalization/finite_field/InfiniteFieldLegalUpper.lean` | `3201cb3e77bc8960e1188aabcbae20077ea09ae7` | legal history-only upper bound |
| `research/nightfall/continuous-causal-phase-20261122/PROOF_PASSPORT.md` | `ba74f57669b9fbea284f19cc0fd526020917cbe6` | [995](https://github.com/d3lefts/d3lefts/pull/995): virtual-history proof; [1000](https://github.com/d3lefts/d3lefts/pull/1000) AI audit |
| `research/nightfall/continuous-phase-norm-threshold-20261122/PROOF_PASSPORT.md` | `3142da6172cb742e3d4a227bebd7706108cce535` | [997](https://github.com/d3lefts/d3lefts/pull/997): genuine-prefix proof and known-radius threshold |
| `research/nightfall/continuous-phase-norm-threshold-20261122/SHARP_MINIMAX.md` | `1ed22d38c5fc5d671e070bfd4f3991ad29e423cb` | [999](https://github.com/d3lefts/d3lefts/pull/999): annulus/sphere minimax, multiway extension |
| `research/nightfall/continuous-phase-norm-threshold-20261122/verify_balanced_ternary.py` | `c7b7f6c16f09ca0ca1ef129e74e68ee8b46b7b61` | original finite checker (not copied into the new checker) |
| `research/nightfall/continuous-causal-phase-20261122/TOPOLOGY_SOURCE_AND_DETECTOR_HOLONOMY_20261122.md` | `cba9773e5180f886866e76a9b4bbcbff30910700` | [1047](https://github.com/d3lefts/d3lefts/pull/1047): attained-history projector model |
| `research/nightfall/continuous-causal-phase-20261122/SHARP_ORIENTATION_OPERATOR_GAP_20261122.md` | `94640e3acccd75519271262c0c9190a48fda35f3` | [1094](https://github.com/d3lefts/d3lefts/pull/1094): unit orientation gap |
| `research/nightfall/phase-noise-linear-law-20261122/SHARP_ORDER_NOISE_MODULUS.md` | `189c3478ce3c276461e99528c625d934b155a670` | [1009](https://github.com/d3lefts/d3lefts/pull/1009): all-dimensional lower bound, matching order only in 2D |
| `research/nightfall/continuous-causal-phase-20261122/GLOBAL_PRIORITY_AND_TAME_HOLONOMY_20261122.md` | `6f70e1cca89d1c6ecb7f185c80aa83d0b35ab125` | dated prior-art ledger |

## Named certificate receipts

* #695: head `029661030cc1056ee16ea1ce77e2d8387298a7b9`, https://github.com/d3lefts/d3lefts/actions/runs/44025319533, `Nightfall.InfiniteFieldPhase.Terminal.infinite_field_phase_retrieval_causal_terminal`. End-to-end algebraic theorem.
* #699: head `10839ff172ae2ca5a03349d12fbb49c996e8d640`, https://github.com/d3lefts/d3lefts/actions/runs/44029903697, `Nightfall.ContinuousPhaseObstruction.no_continuous_final_row_all_dimensions`. Architecture-restricted continuity obstruction.
* #1017: head `2620bd55656b97fe3af34626407512413acdd73f`, https://github.com/d3lefts/d3lefts/actions/runs/45051389069, `Nightfall.ProductSphereCausal.no_continuous_causal_exact_recovery_below`. Explicit ProductSphereZero hypothesis remains. Successful receipt is historical and does not imply merger or current-main full integration.
* #1147: paper-level unconditional proof of the classical ProductSphereZero statement, not a full Lean terminal. It is unnecessary to reproduce this longer proof in the article, which cites published topology directly.

## Literature comparison, 2026-11-24

- Chan–Chen–Frick–Hull, arXiv:1902.00935v2: source PDF inspected at Theorem 1.1 and Remark 2.7, including rendered pages 1 and 5. These are the precise external inputs for the Stiefel and product-sphere claims. No novelty claimed for them.
- Ullrich, arXiv:2610.33781v1: direct arXiv request unavailable; accessible mirror https://borowiecki.dev/pdf/2610.33781 inspected (model, Theorem 1, genus proof discussion, later sections). The selector is arbitrary as a function of history; antipodal collisions do not obstruct recovery modulo sign. Different model.
- Krieg–Novak–Ullrich, arXiv:2412.06468: accessible paper and theorem/model passages, rendered first page; the version-dependent logarithmic formula is not needed here. General continuous functional measurements, rather than continuously selected real squared-linear rows.
- Charikar–Wu–Ye, DOI 10.1137/1.9781611976014.9: publisher abstract and bibliographic data accessible; full primary text not obtained. Treat as relevant discrete-adaptive antecedent; no priority claim for n+1 construction.
- Fixed-frame complement property: Balan–Casazza–Edidin (2006). Almost-everywhere distinction: Wei Zhong, DOI 10.1155/2014/384613. Norm retrieval antecedent: Bahmanpour et al., arXiv:1409.8266.
- Search is targeted, not an exhaustive full-text specialist review. No worldwide priority clearance.

## Integration decisions and independent review plan

Lead with genuine-prefix averaging rather than Tietze extension; give the original route as a remark. Include known-radius and exact minimax results, even linear blocks, multiway collisions, actual-history projector holonomy and the noise proof with its dimensional restriction. Use an explicit globally even R4-to-R6 complex quadratic map to demonstrate the architecture distinction. Do not include a claim of optimality for projective-only feedback, all-dimensional sharp noise order, complex phase retrieval, or unrelated correlated simulation/Hilbert projects. Those are separate investigations.

Next audit: specialist independently reconstructs (1) the exact representation in the cited Stiefel theorem, (2) the reachable-prefix parity and collision induction, (3) the zero/tied-magnitude cases in balanced ternary, (4) fixed nonattainment and the annulus/sphere distinction, (5) radial/rotational noisy collision inflation and the feasible-fiber decoder, (6) the two-sheet overlap and lift obstruction. A separate formalization pass can discharge the classical topology premise; do not conflate it with the written proof. Stop after source-checked review draft and finite diagnostics; release requires author authorization.

## v2.0 review reconciliation (24 November 2026)

- Claude's suspected missing radical in Lemma 7.1 and the reported "vand" typo were checked against v1 source and rendered PDF: the radical and the conjunction were already correct. Added explicit squared-norm and distance identities and the dimension/radius hypotheses to Lemma 7.1; added a zero-signal regression with a negative control for the misread norm.
- Expanded the nonzero first-row argument and Vandermonde invertibility; clarified quotient cohomology and genuine-prefix domains; gave the full ternary response and residual formula, multiway collision induction, sheet overlap calculation, and noisy feasible-fiber inequalities. Changed Proposition 6.3 to a remark, retaining its proof. Added MSC 94A12 in place of 65Y20. No headline theorem or formalization scope promoted.
- Charikar–Wu–Ye: publisher PDF and ePDF routes both redirected to abstract/access page (https://epubs.siam.org/doi/abs/10.1137/1.9781611976014.9). Confirmed pp. 47–56, online 17 December 2019, and abstract's adaptive and bounded-bit discrete variants. Stanford publication-index fetch timed out; searches did not yield accessible full text. No full-text comparison or priority claim made. Full chapter remains outstanding.
- Two supplied AI-model reviews are not human peer review. No new Lean compilation or external posting. The noise upper bound remains 2D and projector-only six-versus-seven remains open.

## v3.0 additions (24 November 2026)

Primary repository source notes fetched and read in full in this revision:

| Source | Git blob | Scope |
|---|---|---|
| `research/nightfall/phase-noise-all-n-20261122/ALL_DIMENSION_LINEAR_MODULUS.md` | `0e81bec25b6fa7dd302e5920feb65e33c78f23c4` | #1020 polynomial/Mahler all-n noise upper; credit parallel #1011 for same high-level theorem by a different method |
| `research/nightfall/phase-noise-all-n-20261122/check_polynomial_noise.py` | `69b059f316bfcd5b5019fec704ba0cc1582177a2` | original rational checker, inspected; v3 checker uses Lagrange basis instead of matrix inversion |
| `research/nightfall/continuous-causal-phase-20261122/FULL_RANK_CAUSAL_PREFIX_BU_OBSTRUCTION_20261122.md` | `bb5880ccede9221020c347b557ac89496659baad` | #1047 full-rank conjugacy, arbitrary continuous continuation, rank-loss necessity |
| `research/nightfall/continuous-causal-phase-20261122/SHARP_ONSET_OF_DETECTOR_HOLONOMY_20261122.md` | `a6193410c1b01416e0c3472cd1eaa5ba6223f5f8` | #1047 contractibility, earliest normalized lift defect at stage four |
| `research/nightfall/pr1000-phase-retrieval-robustness/BALL_ERASURE_SATURATION.md` | `945e75f11301d06c676eadb815f4bf0cadf09747` | #1001 whole-ball noise erasure and saturation |

#1020 historical exact-head CI: 1bcde03cc0ffbbf341e8dc3e84a8b8cdb6744206, run 45051339170. The written proof, not its finite regression, establishes the all-dimensional upper order. All four additions are written proofs; no new terminal Lean certificate is claimed. v3 supersedes the earlier 2D-only noise limitation while retaining the explicit 2D constant. The fourth-stage onset is for normalized detectors on the full real signal space; the n+2 onset remains sharp under the stronger full-rank-prefix assumption. The six-vs-seven attained-projector problem remains open. The review-conversation sentence was removed from the manuscript. Prior full-text access limitation for Charikar–Wu–Ye remains unchanged. No external submission.

## v4.0 (24 November 2026)

Shortened the abstract to emphasize the sharp exact threshold, minimax attainment, fixed-dimension noise exponent, and projector/prefix obstruction. Made attainable-history continuity explicit in Corollary 6.3 and clarified that continuity in the signal is automatic for each fixed row, not arbitrary discontinuous causal selection. All mathematical proofs retained. Reran both finite diagnostic scripts; no new Lean compilation, no independent fresh-session review, and no external posting. Charikar–Wu–Ye full-text access limitation remains as recorded above.

## v5.0 (24 November 2026)

The abstract now specifies the 2n−2 reading budget. Source checks against v4 confirm that all theorem, lemma, proposition, corollary, remark and proof environments are byte-identical. Added citations for Ehler–Kunis (SampTA 2013, §§II.A–B, primary PDF), Fickus–Mixon–Nelson–Wang (arXiv:1307.7176), Heinosaari–Mazzarella–Wolf (arXiv:1109.5478), Wang–Xu (arXiv:1605.08034), Bandeira–Cahill–Mixon–Nelson (arXiv:1302.4618), and Balan–Wang (arXiv:1308.4718), checked against accessible abstracts/metadata. Ullrich's software repository https://github.com/mario-ullrich/Lean-ContMeasurements documents ordinary Borsuk–Ulam and the distinct adaptive continuous-functional model; its README was inspected but its kernel build was not rerun. These references are not claimed to prove our causal thresholds. Charikar–Wu–Ye's full chapter remains inaccessible. Existing mathematical and formal certificate scopes remain unchanged. Both exact finite checkers replayed successfully; no new Lean compilation or external submission. Fresh-session independent review remains separate.

## v6.0 (24 November 2026) — mixed-character threshold

Supplied independent model review of v5 identifies the hybrid obstruction for six normalized-projector readings in R4. The revision combines genuine-prefix symmetrization (#997), first-three liftability (#1047), the general representation-valued causal obstruction (#1149), and the published topology of Chan–Chen–Frick–Hull (arXiv:1902.00935v2, Remarks 2.7–2.9). The topology source was reopened and Remarks 2.7–2.9 and Theorem 1.1 checked; the pure-character deletion and mixed-character binomial recurrence are explicit in that source. No originality claim is made for the underlying topology. The new application in this revision is the hybrid sensing obstruction and exact threshold in dimensions n=2^k+1 or 2^k+2, k>=0, with a complete arithmetic classification of the three-lift certificate. The mixed coordinate can be the difference of actual continuous even outputs; the symmetric quadratic average is a special case. No rank or normalization is required of the later even outputs. Full-space normalized projector count is the claimed exact threshold; the annular collision extension assumes the indicated oriented stages lift on the domain. Other dimensions are unresolved by this criterion. The broader noise class requires continuity only on noiseless attainable histories and rows defined on all noisy prefixes. Lattimore–Hao (2021), arXiv:2106.01660, is credited for the distinct stochastic bandit model. Detailed PR and run receipts are in Appendix A; the local coordinate-first proposition is retained because its weaker path-continuity hypothesis is not implied by the global continuation theorem. The two earlier diagnostics and new check_mixed_character.py were run in this revision. The new theorem is a written proof, not Lean-certified or independently human-refereed. No fresh Lean replay, external submission or comprehensive new priority clearance is claimed. The Charikar–Wu–Ye full-text limitation remains unchanged.

## v7.0 (24 November 2026) — final manuscript

Source additions and scope:

- `research/nightfall/continuous-causal-phase-20261122/SHARP_ONSET_OF_DETECTOR_HOLONOMY_20261122.md` (blob `a6193410c1b01416e0c3472cd1eaa5ba6223f5f8`, PR #1047): rank-at-most-one PSD fields with zero gain, first two factorizations, explicit third-stage obstruction. The one-pure-stage threshold is a corollary of v6's hybrid theorem; exact one-lift coverage is n=2^k+1. The proof of this threshold allows a zero first detector, and arbitrary continuous even subsequent outputs.
- `research/nightfall/continuous-causal-phase-20261122/UNIVERSAL_EQUIVARIANT_CAUSAL_OBSTRUCTION_THEOREM_20261122.md` (PR #1149): nonlinear odd sensors followed by even readouts. The present manuscript uses actual-prefix sum/difference symmetrization rather than virtual histories. The all-mixed binary cutoff is also credited to the note; its characteristic-class mechanism is classical.
- `research/nightfall/phase-noise-linear-law-20261122/ALL_DIMENSIONS_FIXED_UPPER.md` (blob `a35418b59fe3648b4d9ea29e125ff9fe5d8121f7`, PR #1011): positive-width annulus and sphere small-noise extensions. Reconstructed the lower proofs, including invariant comparison radii, cap rotation and exact causal replay. For the annular upper bound reused the v6 polynomial product estimate with the near-axis cutoff enlarged as a function of the fixed radius ratio. For the sphere upper bound made the rank-one Frobenius identity and compact injectivity step explicit. These are fixed-dimension, small-noise statements, not uniform-in-radius-ratio estimates or efficient decoder claims. Sphere upper rows can be independent of noise. No new Lean theorem or separate non-author review of these integrated extensions is claimed.

Final finite diagnostic additions: exact one-lift parity through n=8192, odd nonlinear sensor character checks, zero-gain PSD determinant and trace checks, spherical Frobenius identities, annular comparison-radii inequalities. All four diagnostic scripts replayed. Existing certificates remain scoped as previously recorded. No external posting; Charikar–Wu–Ye full chapter access limitation remains unresolved. Optional robust forced-zero perturbation bound omitted to keep the final paper focused.
