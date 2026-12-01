# Causal Observation v1.0 — manuscript source continuation

Exact PDF SHA-256: 63acf4c6af88667910b842eac50dbaf9c23bd2fcf8e9a2db81f434882312575f.

The manuscript project is built by copying original blobs from the recovered
source commit. source-closure.json records exact provenance and missing imports.
CausalObservationDeadline.lean constructs finite history-selected schedules,
retaining the residual law across target changes, and proves the single-budget
composition and the exact pathwise read cap from actual stage constructors.
The guarded real-budget stage is connected to the existing proof.

Still needed: prove the printed degree-profile stage construction (not the
archived weaker coefficient), guarded floor and zero-envelope endpoints,
equivalence between recorded section and original selected target, actual
capped-policy construction with same histories off abort, and remaining
diminishing-difference and common-information lower-bound obligations.
No E2E selector or full-manuscript acceptance claim; no Lean job triggered.

## Exact guarded coefficient

CausalObservationGuardFloor.lean strengthens the actual heavy-coordinate prepass and stage budget to the manuscript's floor coefficient and adds the A=0 endpoint via the actual paid guard tree. These are candidate Lean proof bodies, not new proof assumptions. The mixed degree-profile stage remains outstanding.

## Actual capped policy

CausalObservationTruncate.lean implements the capped Schedule itself, not just cap arithmetic. The no-read suffix selects targets using its own frozen paid history and reports conditional means. Candidate proofs establish release legality, min(m,n) read bound, exact path coupling off abort, and mean reporting after abort. Remaining: identify actual path measure with posterior weights, show section target matches original on every reached cylinder, and combine report-wise risk with finite-law cap and union estimates.

- Proposition 6.1: added source proof candidates for decreasing-difference envelopes K, 2K, and 4K from full fractional rows on finite common chains. Section/reversal and heterogeneous-alphabet bridges still require review. No compiler or certificate run.
