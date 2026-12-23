# NIGHTFALL manuscript certification — canonical workflow

Credit: Claude's single-project diagnostics and receipt design, verified run [46561570241](https://github.com/d3lefts/d3lefts/actions/runs/46561570241). This migration preserves the stricter main-branch source runner (no generated proof source, exact source hashes, frozen proposition checks).

1. Recover immutable existing receipts first. For historical coverage audits use the old orchestrator's required `coverage_id`; it no longer starts new proof matrices.
2. One manuscript, one project under `research/nightfall/<name>/project`, one Main import closure. Freeze and review propositions against the manuscript before proof construction.
3. Create a replay-unit JSON with id, directory, modules (normally ["Main"]), declarations and, for new manuscripts, statement_module, statement_sha256 and statement_types (every endpoint mapped to a frozen proposition). Maintain the reviewed numbered-claim coverage inventory separately. Never silently change a reviewed statement.
4. On the manuscript's `cert/<name>` branch point `.nightfall/certify.json` to the unit using {"unit":"research/nightfall/<name>/REPLAY_UNIT.json"}; push once and inspect diagnostics. Alternatively dispatch the canonical workflow with the repository-relative unit path. Main defaults to the tiny typed compiler smoke fixture, not a live manuscript.
5. Diagnostics compile the transitive local import closure with a development-only cache. Failed/skipped modules block clean replay; unrelated legacy modules outside the closure do not block it. No blind pushes or local compiler installs.
6. The receipt job starts fresh with pinned compiler/Mathlib, compiles exact committed sources, independently kernel-checks every local module, and verifies named endpoint axioms (and frozen proposition types where supplied). A nonzero runner exit, missing success marker, missing source hashes or missing receipt fails the job. Failed runs upload diagnostics under a different artifact name. Only successful runs upload kernel-receipt.
7. A green run certifies the named Lean endpoints, not automatically the manuscript. Independent review must compare all numbered claims and hypotheses to the exact PDF hash and to the audited endpoints; only then record manuscript E2E closure. The semantic gate is separate from kernel execution so incomplete metadata never blocks diagnostic work. Legacy untyped units may be replayed but are not new typed manuscript closure.

PRs changing the canonical workflow/dev compiler run the typed smoke fixture through both jobs; the existing historical controller retains negative source-runner regressions. Do not rerun the seven historical papers merely to migrate infrastructure.

## Repair without moving the manuscript boundary

For a typed manuscript, use the existing inventory selector (`{"inventory":"…"}`), not a plain unit, to bind the obligation IDs and PDF digest to the canonical kernel artifact. Supply `obligations` only to focus individual repairs. A typed full-scope receipt covers every named endpoint of that selected inventory. It still requires independent semantic sign-off before anyone calls the manuscript E2E certified.

Before integrating a repair, compare the immutable reviewed inventory and compiler lock to the candidate:

```sh
git show "$REVIEWED_COMMIT:$INVENTORY" > /tmp/nightfall-reviewed.json
git show "$REVIEWED_COMMIT:docs/lean-compiler-lock.json" > /tmp/nightfall-reviewed-pin.json
python3 scripts/nightfall_repair_contract.py /tmp/nightfall-reviewed.json "$INVENTORY" \
  --baseline-pin /tmp/nightfall-reviewed-pin.json \
  --candidate-pin docs/lean-compiler-lock.json
```

This verifies the frozen PDF identity, review reference, compiler lock, statement module/hash, and every obligation's source locator and typed endpoints. Moving proof files, fixing implementations and appending historical evidence are allowed. A failed check is a changed contract, not a Lean error: preserve the old receipts, obtain author/reviewer sign-off on the changed claims, and issue a new baseline. This check does not block independent component compilation.

The diagnostics and clean replay reconstruct their selection from the same checkout and exchange only a digest. This keeps large endpoint lists out of shell environment variables and detects selection drift. The canonical clean runner refuses dirty or untracked source inputs, and its successful `receipt.json` records the commit, compiler lock, source-closure hash, exact declarations, scope, and typed manuscript boundary when selected. Historical standalone replay entrypoints retain their original behavior; a focused or standalone receipt never substitutes for the canonical full-manuscript replay.

For a new typed inventory, copy the reviewed `statement-sources.json` mapping into the unit's `statement_sources` lock. It freezes every repository module reached from the statement file (external dependencies are covered by the compiler lock). This matters even when `Statements.lean` itself is untouched: a changed imported definition can silently change the mathematical claim. A proof-only module is outside this lock unless the statement imports it. Existing units without the new field still run; receipts say whether the model closure was locked. Review and confirm this lock before using an inventory as a new signed baseline.

## Public proof receipt storage

The `proof-receipt-data` branch is a generated evidence ledger, not a proof source or a publication-status decision. New successful scans publish [a compact manifest](https://github.com/d3lefts/d3lefts/blob/proof-receipt-data/proof-receipts-manifest.json) and immutable, SHA-256-addressed receipt batches. The writer reads one pinned branch commit, validates the existing batches, emits at most 750,000 bytes per JSON batch, and fast-forwards the branch once. A concurrent writer is rejected rather than overwritten. Scan checkpoints are separate from named receipt batches. The legacy `proof-receipts-live.json` remains frozen and provides the migration input when no manifest exists.

- The [Evidence Atlas](evidence-atlas.html) reads only the compact manifest under normal operation. The [Proof Receipt Index](proof-receipts.html) loads recent entries first; its full-index control explicitly reads and verifies the batches.
- For offline custody, download the bundle as a checkout of one exact data-branch commit. Verify each path, byte size and SHA-256 against that commit's manifest before joining the record arrays. Order by run, job and declaration when displaying results. The bundled `proof-receipt-scan.json` artifact continues to use the historical full-index shape.
- A partial scan preserves all validated entries and reports its budget status. Unresolved leads remain separate. A new named observation does not establish independent review or new manuscript coverage.
