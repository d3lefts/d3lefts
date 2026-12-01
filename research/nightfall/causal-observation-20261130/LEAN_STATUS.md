# Causal Observation v1.0 — Lean source checkpoint (2026-11-30)

Exact manuscript PDF SHA-256: `63acf4c6af88667910b842eac50dbaf9c23bd2fcf8e9a2db81f434882312575f`.
Exact TeX SHA-256: `9038195d740da34db47f02e229cf03bd01fa26d8318cf2eb20c0374b3b866999`.

Status: **author-written Lean proof candidates, not compiled or manuscript certified**.
No complete coverage inventory is asserted; no compiler or certification workflow changes.
The existing PaperVI/Route1 model is reused; these modules import that actual model.
Do not accept a name-only or premise-only correspondence as full certification.

## New source

* `CausalObservationOscillation.lean`: full-coordinate oscillation envelope and restriction, coordinate path bound, weighted Jensen/contrast, actual independent maximal-star seed source mean comparison and latent variance bound in squared TV; numerical guarded selection conditional on the sharp information inequality.
* `CausalObservationPrivate.lean`: finite pair variance identity and quarter-range cap, actual coordinate resampling, all-level ANOVA Efron–Stein, private variance and light-coordinate cap.
* `CausalObservationBudget.lean`: actual release-legal finite query/advance tree, pathwise read cap, exact actual residual-information telescoping including zero-mass branches, one shared information count, finite large-coordinate bound and scalar cap/feedback/lower-bound arithmetic.

## Obligation correspondence and outstanding proof units

| Manuscript | Source/recovery | Remaining |
|---|---|---|
| Definition 1.1, Theorem 1.2 (profiles and terminal) | new Envelope, CausalTree, causalLegal | actual history-selected target / guard set / degree profile model, section on paid history, policy constructor, stage phases and exact expected private query count, actual deadline estimates and risk, actual cap/coupling and joint error probability; one terminal over these definitions |
| Section 2 minimizing finite mixture | Route1WynerGeneral; earlier finite convex-hull argument | exact compact attainment at the infimum, not just any strict upper approximation |
| Lemma 2.1 | Route1WynerSimulation.info_chain, new causal_information_telescope, single_information_budget | expectation interpretation and exact source-policy terminal composition |
| Lemma 3.1 | new latent_variance_tv, private_variance_cap | actual finite-mixture normalization and source composition, **sharp factor 2 Pinsker** and maximum bound |
| Proposition 3.2 | new envelope_section, light_private_cap, large_coordinate_count, guarded_gain | actual guard and large-coordinate querying, supported posterior source gain, recursive selection and termination |
| Corollary 3.3 | PaperVIRiskTree.frontier_risk_exact, PaperVIStageBudget.risk_block_budget | actual source guarded choice, exact rounding and zero CW endpoint |
| Lemma 4.1 | PaperVIProjectedCrux, PaperVILinearCharge, QuadraticWynerSeedAverage | exact printed constants (existing switching constant is weaker); product degree 5/2 influence coefficient and sharp switching, exact factor 2 Pinsker; do not substitute asymptotic equivalence for statement equality |
| Lemma 4.2 | PaperVISquaredEnergy.Phi2_sum, Phi2_le_degree_mvar | reuse on dynamic targets frozen within phase |
| Proposition 4.3 | PaperVIStageBudget, PaperVIGeneralLatentTerminal | stopped phase count for the printed coefficients, mixed stage composition |
| Proposition 5.1 | archived AdaptiveInstrumentDegree.lean and AdaptiveInstrumentWyner.lean in PR #1210 | inspect exact source/receipts, finite CP instrument semantics and scalar degree terminal; archive was not promoted as a full certificate |
| Proposition 6.1 | PR #1243 guarded-envelope mathematical proof | actual diminishing-difference row bounds on finite chains and guard sections |
| Corollary 6.2 | new feedback_uniform_bound | actual fixed-control selected target, L2 triangle/recurrence and time-dependent convolution |
| Proposition 7.1 | new independent_mean_count (arithmetic only) | actual fair-bit adaptive cylinder leaf variance, conditional mean minimization |
| Proposition 7.2 | PR #1095 affine-code Wyner identity is a recovery lead | random code existence/finite Hoeffding, exact minimum distance, global Hamming-Lipschitz extension, exact code common information, adaptive affine fiber and nondegenerate polar-form bias inequality, integrate actual risk |

The exact theorem numbering must be independently checked against the PDF before a reviewed Statements.lean and the canonical replay manifest are frozen. The table is an implementation ledger, not an acceptance gate. The existing Paper VI theorem has a different numerical switching constant from the one printed in Causal Observation; it cannot discharge the latter merely by matching rates.

## Shuffle v2.1.5 receipt preservation

The original v2.1 manuscript was reconciled in successful run [46508609366](https://github.com/d3lefts/d3lefts/actions/runs/46508609366), with the [closure artifact](https://github.com/d3lefts/d3lefts/actions/runs/46508609366/artifacts/15421003843) and original coverage inventory at commit `8d5e0c28f0af64e3eab9f15dbd471e1c4eed6f09`. Original source commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. Original PDF SHA256 `3afe900a0ea0308486f4b3cec5460aa0097607ab1e609df3f37910da073558dd`; editorial v2.1.5 PDF SHA256 `4b5ec6720b3522a91cc281caba9d329cd714f15b54437173f431783bb111acc6`, TeX SHA256 `31adf1cedd4a08a7db85963d5d5c2319bb409384921ec6cce9cc48fe23a862d0`. A direct TeX diff in this session showed changes confined to style/preamble/front matter, float placement and wording of the label-rank lead-in, certification and credit/priority paragraphs. No changed theorem, proof argument, table values or lower witness. This is an author-side version correspondence record; the original receipt is not reissued under the new PDF hash and no compilation is necessary to check unchanged proofs.

## Next decisive work

Compile only the new source against exact dependency objects on the pinned runner, repair actual diagnostics, obtain independent statement review, and complete the missing source-connected endpoints. Do not start a full manuscript closure on an incomplete inventory or rerun Shuffle.

## Follow-up source checkpoint (2026-12-01 UTC)

Eight additional source candidates are now present on the CO branch; they have not yet been kernel replayed. No proof status is promoted by a source commit.

| New source | Implemented candidate | Residual obligation |
|---|---|---|
| CausalObservationDepth.lean | Actual guard and heavy prepasses, fixed information block, floor/ceiling bound and zero-envelope/zero-round cases | Optimum-mixture bridge and min(n, depth), check exact source statements and kernel |
| CausalObservationFeedback.lean | Weighted finite L2 majorant and actual same-innovation reference/observer trajectories | Connect to capped/uncapped source risk, fixed-control admissibility, explicit convolution and uniform bound |
| CausalObservationDiminishing.lean | Full-row finite-chain corner envelope at K, 2K, 4K | Restriction and coordinate reversal transport, kernel |
| CausalObservationTerminal.lean | Paid-history task selection, posterior section, actual finite-horizon schedule, deadline invariant and shared-budget assembly | Discharge StageExists from actual manuscript profiles on reachable histories (not an assumed global bound); normalized-source expectation semantics, exact private coefficients |
| CausalObservationCap.lean | Actual cap, frozen history with reselected targets, pathwise no-abort report coupling, abort mass bound | Deadline-cylinder risk integration, joint probability bound, correspondence to schedule expected count |
| CausalObservationCodeLower.lean | Isolated support implies exact general-latent Wyner entropy, Hamming triangle and isolation | Uniform-code entropy/cardinality, random linear-code existence, bounded Lipschitz extension, affine-fiber bent bias and integrated adaptive lower bound |
| CausalObservationDegree.lean | Sharp rare-event charge 1/(2916 K d^4), actual stopped degree-phase tree conditional on local dichotomy | Sharp continuous small-switch Markov inequality, projected influence at exact printed coefficients, staged private sum and released-coordinate selection |
| CausalObservationInstrumentBridge.lean | Complex matrix realification and actual two-address query update/degree representation | Arbitrary finite CP instrument physical cone/range and full tree correspondence |

Global cross-directory import preflight #1312 passed its independent workflow (38 regression tests, actual 151-module Q2 import closure, pinned kernel smoke) and was merged as 146660c0f0dfe090784b756e63424f4b32ccb4d2. The CO branch has adopted the exact shared runner/controller source. Previous failed replays remain historical records. New scoped replay is not a complete typed Main and cannot promote manuscript coverage. No new global compiler changes. Freeze reviewed Statements.lean and Main.lean only after all source endpoints are implemented and correspondence is checked.
