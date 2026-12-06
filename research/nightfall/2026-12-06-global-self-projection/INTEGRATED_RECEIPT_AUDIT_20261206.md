# GSP integrated certification audit — 2026-12-06

Status: **verified integrated partial typed coverage, not full manuscript-equivalent certification**.

## Immutable baseline
- Manuscript source commit: 08595f778f90b753d4bef561e6f18cec3be40d17.
- Manuscript TeX SHA-256: f375d2dfe601cdf5b10bcc4bf9d550c044faa933e3107e9f77bb72223802d85c.
- Integrated proof commit: eff7c557fbeddf3d658e8f6c42cca618878e2452.
- Unit: .nightfall/units/gsp-all-numbered-partial-coverage.json.
- Fresh kernel replay: https://github.com/d3lefts/d3lefts/actions/runs/47713124412 (diagnostics and receipt success).
- Receipt job: 146284218335; artifact 16014901885, archive SHA-256 bdf45aac688ce65af5ba5bf8b71152af542f66a782f6aecf99bdd64254850ad2 (artifact metadata inspected).
- Job logs independently inspected for compiler-lock pass, 67-source-module import preflight, 53 named declarations, frozen statement audit 62f454aa4cdc474f19767b014f16f834326546545bba34de65759708b2ccab6e and source-only kernel replay pass. Allowed axioms only: propext, Classical.choice, Quot.sound.
- Lean v4.36.0-rc2 and pinned Mathlib commit 9d581dfff2e41de989072ea63abf3daf69311520 unchanged.

All 29 numbered manuscript results have substantive typed coverage in this integrated unit. This is not a proof of exact equivalence of each manuscript result to its endpoint(s); do not relabel the partial-coverage unit as full certification. ENDPOINT_INTAKE.json retains original obligations and historical states; it is not a current receipt count.

## New isolated proof work
- Quantum exact attainment (§6.4–6.5): cert/gsp-orthogonal-attainment-20261206, commit 9340f2e09b742b98015412af0dd43eb77dfd8f3a, run https://github.com/d3lefts/d3lefts/actions/runs/47715032602. Initial run 47714700977 failed on two dependent family linear-map/function coercions; eta expansion repaired them. Diagnostics pass; fresh kernel receipt pending at checkpoint. Four named declarations. Basis label and graph-dependent classical update construction, exact local dimensions, all-word record reproduction; not full matrix/CPTP-model equivalence or arbitrary quantum channel locality. Statement source SHA-256 9582050c5a604a54b68c4357061fca027e11ed9643445db96d685343aee7bbd7.
- Parity ring (unnumbered §5.1): cert/gsp-ring-example-20261206, commit 54dae06ec6761956073c7a0e2323d9c5dfd314b1, run https://github.com/d3lefts/d3lefts/actions/runs/47715289712. Initial run 47714984302 failed on sum notation, a beta-reduction rewrite, and finite-function instance inference; repaired and rerun. Thirteen named declarations: passive/controlled quotient, two-record converse, arbitrary alphabet minima, reduced-state edge protocol, cardinal saving. Pending CI at checkpoint; stronger arbitrary-encoding edge converse and XOR costs remain scope checks.
- Parallel quantum entropy probe left untouched. Last inspected commit 11150e7156c5477d7495bed3c9d7748a92094116, run 47714884572 failed; no credit for quantum approximate converse.

## Closure gate
1. Check fresh receipts for both new units, then reconcile with current integrated head. Do not duplicate already running parallel work.
2. Close §4.4 actual quantum random-access converse on pinned dependencies, with basis experiments and operational decoder; verify classical and quantum specializations, TV/error assumptions.
3. Audit all numbered statement clauses against frozen TeX, particularly local graph/edge/feedback semantics, exact example invariant/period/information costs, operational quantum channel equivalence, nonlinear actual-law and asymptotics, local minima tables.
4. Cover remaining unnumbered groups: §2.1 adaptive instrument quotient; §3.2 central minimum/row inclusion; §5.1 ring protocol and operation counts; §7 arbitrary-prior conditional cosets and predictive operator system; §8.3 one-step TV coupling/frontier.
5. Freeze exact endpoint types and source hashes in a manuscript-complete inventory; replay a single integrated unit from source with the pinned compiler and named axiom audit. Independent non-author statement/proof review remains required for the Nightfall theorem gate. No publication or full-certification claim authorized by this audit.

No source theorem weakened, no compiler pin changed, no merge into main, no publication. The proof candidates remain distinct from the verified baseline.