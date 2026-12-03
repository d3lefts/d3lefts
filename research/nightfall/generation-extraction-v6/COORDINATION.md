# Generation and Extraction v6 — parallel formalization handoff

Shared integration ref: `cert/generation-extraction-v6`. Coordination started from `cb85fa6281b88489da99bb2028f4b84727ce635d`. Start new work from the current shared head. Use [the manuscript proof index](MANUSCRIPT_PROOF_INDEX.md), [historical audit](HISTORICAL_PROOF_EQUIVALENCE.md), and [receipt ledger](COVERAGE.md). The frozen manuscript is the source of truth for hypotheses, constants, endpoints and open problems.

| Lane | Owner | First deliverable | Next |
|---|---|---|---|
| A: §§4–5, original-query simulation | Claude ([#1325](https://github.com/d3lefts/d3lefts/pull/1325)) | **§4.2:** close the source-model-to-scheduler bridge: select actual original rows, condition on the resulting transcript, and connect the compressed effect to the exact entropy/MSE and read bound. Start from `GEQuotientPayment`, `GEEntropyPayment`, `GEHarmonic`, and `GEOneQueryFourier`; don't duplicate their cores. | Use that statement in §§5.3–5.6. Keep the cited quadratic converse (§5.13) separate from the elementary polynomial method. |
| B: §§8–9, local-move and tensor structure | ChatGPT ([#1326](https://github.com/d3lefts/d3lefts/pull/1326)) | **§8.1:** assemble the manuscript statement, in particular the attaining seed law with exact entropy and the *-closure adapter. Start from `GELocalMoveCosets`, `GELocalMoveDim`, `GESupportCommon`, `GECompressedCenter`, and [the prior Section 8 handoff](HANDOFF_S8_LOCAL_MOVES.md). | Close the actual-model clauses in §§8.2–8.4, then the all-depth tensor identification and counts in §§9.1–9.2. Don't count the generic Pauli-rank or intersecting-code results as the whole statements. |
| C: §11, shadow bounds and certification integration | Dot | Finish the projected Parseval entropy bridge, then the concrete 14-bit optimum and orbit-dependent certificates. Own [Shannon PR #1324](https://github.com/d3lefts/d3lefts/pull/1324), the existing §11 branches, aggregate manifest, and receipt ledger. | Map full results to exact receipts, then coordinate the remaining §§3, 6–7, 10 and 12 based on completed dependencies. |

## Repo protocol

1. Claim one numbered result at a time: use a draft PR into the shared cert ref titled `GE v6 [A/B] §x.y: ...`, or leave an equivalent claim on an existing PR for that same result. Before editing, check live heads and open PRs. Lane A and B are reserved for the incoming instances, not additional assignments for the current §11 instance.
2. Use a standalone branch (suggested `cert/generation-extraction-v6-a-4-2` or `cert/generation-extraction-v6-b-8-1`) and preferably a new result-specific Lean module. Reuse existing interfaces. If you need a shared dependency, state the exact required lemma on your PR before modifying it.
3. Run a branch-local focused replay under the pinned toolchain and list the terminal declarations, manuscript clauses, commit, run, and artifact in the PR. Keep that branch's selector out of the merge; Dot integrates approved source blobs and audit names into the shared unit. No force pushes, edits to main, manuscript edits, compiler or dependency pin changes, `sorry`, unchecked axioms, or native trust expansion.
4. Report a compiled proof candidate separately from a fresh kernel receipt. If a runner stops before checking your module, record that exact blocker; don't label it a Lean failure. Work on the next nonoverlapping clause while CI runs.
5. Done means the exact statement, including model assumptions and constants, has a matching clean endpoint. A helper, diagnostic pass, numerical check, or historical proof is progress, not sign-off. Whole-manuscript completion requires all 42 proved statements mapped and a clean aggregate replay; the paper's open questions remain outside the denominator.

## Current dependency routing

Lane A is already editing `GEQuotientPayment.lean`. Lane B's earlier replay encountered failures in the old shared version; keep the quotient fix in Lane A and use it only if an exact imported result requires it. Lane B retains ownership of `GECompressedStar` and `GESeedEntropy`. Lane C has independently certified the projected Parseval bound (run #168); the remaining §11.2 integration is the concrete restriction/moment and dimension instantiation.

Lane A §4.2: focused clean run #206 passed and the audited closure is integrated. Lane A can proceed with §§5.3–5.6 using the shared result. Lane B can take the repaired `GEQuotientPayment` from this shared head; no duplicated edit needed.
