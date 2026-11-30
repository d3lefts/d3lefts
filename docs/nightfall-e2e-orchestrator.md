# Manuscript Lean certification

## Default workflow

1. Close the mathematical manuscript and freeze its exact SHA-256.
2. Recover existing proof sources and receipts. Complete all Lean definitions and proofs in one shared project directory, with one coherent model. Use ordinary Lean modules and a terminal Main.lean importing the entire proof chain. Resolve actual Lean diagnostics on the pinned GitHub compiler; no local compiler.
3. Submit the reviewed manuscript coverage inventory and one source-only replay unit. The shared runner compiles the transitive import graph in a single pinned environment, independently checks the kernels, audits all required declarations and produces the full manuscript receipt. Repair any compiler failure in the source, not the infrastructure.

## Input

Use .nightfall/coverage/<id>.json with schema nightfall-manuscript-coverage/v1, coverage_id, manuscript, manuscript_sha256, review_reference, obligations (id, location, declarations), and replay_units. For a new manuscript, replay_units has one entry:

```json
{
  "id": "manuscript",
  "directory": "research/nightfall/example",
  "modules": ["Main"],
  "declarations": ["Example.main"],
  "statement_module": "Statements",
  "statement_sha256": "<SHA-256 of reviewed Statements.lean>",
  "statement_types": {"Example.main": "Example.Spec.main"}
}
```

Place source under the directory's project/ subdirectory. The runner discovers transitive local imports automatically; Mathlib and Lean stay pinned. No copied definitions, new Lake project, bespoke run.sh, per-lemma workflow or additional compiler lock. Use the same definitions for every theorem. Freeze Statements.lean before proof construction, with each reviewed proposition defined over the shared actual model and no extra hypotheses. Main imports it. Each endpoint must typecheck against the frozen proposition in a generated Lean audit, not merely have a matching name. The manuscript inventory must map the actual entire manuscript, including hypotheses and theorem meanings; names alone are insufficient. Model and statement correspondence still requires mathematical review; a hash is not a semantic reviewer. Read cached diagnostic feedback before pushing another revision. New full certification requires a single typed Main replay; legacy archives remain supported for historical receipts only.

Use the existing controller workflow_dispatch manuscript_id input, or commit the small identity pointer .nightfall/e2e.json on a nightfall/e2e-* branch. The pointer needs only schema nightfall-e2e/v1, coverage_id, manuscript and manuscript_sha256. New inventories may live on the source branch until merged; already registered manuscript identities are read from main.

## Acceptance and evidence

The only full closure status is manuscript-e2e-certified. Proof search, diagnostic compilation, source candidates and individual successful jobs are not a full manuscript certificate. The source-only runner copies checked-in Lean bytes unchanged, records source hashes and refuses explicit unfinished proof placeholders. No generated proof is silently substituted for the checked-in source. Original verified receipts remain reusable; fully covered archived manuscripts require zero new Lean compilation. Existing historical runners, exact comparator evidence and archived receipts remain supported. New source-only plans cannot split a manuscript across multiple replay units. Do not rebuild old papers to test unrelated infrastructure.

Controller regression tests and positive/negative compiler smoke tests run only for relevant engineering PRs, not manuscript coverage edits or ordinary manuscript replays. Independent component diagnostics remain available; missing proofs cannot be hidden by a green partial result.

The compiler lock, original proof sources and archived run identities are unchanged.
