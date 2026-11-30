# NIGHTFALL one-entry manuscript certification

One request owns the full transition from an independently reviewed author-side proof to complete named Lean certification. A failed compile is a diagnostic inside the task, not a deliverable.

1. Recover the reviewed full manuscript mapping and original receipts, bound to the exact manuscript hash. If complete, reconcile without Lean.
2. Translate uncovered proof obligations into actual Lean statements and proofs using the pinned Mathlib and existing NIGHTFALL sources first. Prepare the complete dependency chain; group shared dependencies and parallelize independent chains. For ordinary proof modules, use the shared runner instead of authoring a new shell script, Lake project, release lock, comparator or passport.
3. Submit the source batch and inventory on the manuscript branch. Repair actual compiler diagnostics within the same task; retain all accepted original receipts. Only the full closure is success.

A direct unit in the existing manifest:

```json
{"id":"main-theorems","directory":"research/nightfall/example","modules":["Definitions","Proofs","Terminal"],"declarations":["Example.main"],"inputs":[]}
```

Ordered modules are relative to the unit directory, dotted names map to nested paths. The shared runner verifies the Lean and Mathlib pins, restores cached dependencies before copying manuscript sources, compiles each specified module, runs fresh leanchecker replay, and generates its own named axiom audit. It records exact source hashes. Legacy runner units and original receipts remain supported. No active manuscript branches are changed by this integration.

The full reviewed coverage inventory remains the acceptance criterion. The shared engine is not a proof-producing agent: an independent paper proof does not guarantee first-attempt Lean elaboration. One user request is the target, not a guarantee of one compiler invocation. Do not ask the owner to repeat authorization for repairs.

## Prior controller reference

# Receipt-first manuscript certification controller

Opt-in only. Existing compiler workflows and active certification branches are unchanged.

For a new manuscript branch named `nightfall/e2e-<name>`, commit all independent replay units and `.nightfall/e2e.json` together. Each unit directory must provide its existing pinned, fail-closed `run.sh <evidence-directory>`. This controller does not modify Lean, the compiler lock, proof statements, or the runner's exact type/axiom/comparator checks. Declare every external repository input (including shared scripts and pins) in `inputs`; keep all other dependencies locked in the unit directory. Do not use implicit cross-unit build state: each unit must independently replay its own imports. Use a final unit to replay any actual cross-unit theorem; its directory and input paths must include all dependencies.

Example manifest (illustrative, not an active certification):

```json
{
  "schema": "nightfall-e2e/v1",
  "manuscript": "Example v1",
  "units": [{
    "id": "wave-1",
    "directory": "research/nightfall/example-wave1",
    "inputs": ["docs/lean-compiler-lock.json", "lean-toolchain"],
    "declarations": ["Example.main"],
    "legacy": []
  }]
}
```

To reuse a verified older unit, add its exact original successful run ID, workflow path, job name and proof step name to its `legacy` list. The controller checks the original same-repository push/dispatch run and successful proof step, and compares Git object identities of the whole unit directory, external inputs and legacy workflow at the original and current commits. Legacy endpoint coverage must be mapped accurately by the manifest author; a success does not establish arbitrary new declarations. Preserve old workflow files while migrating. No legacy run is started.

Every qualifying branch push starts the controller. Independent units are replayed in parallel (up to four) without fail-fast; the original pinned runner remains responsible for checking theorem types and axioms. Controller history is paginated across the branch and other branches and searched for identical inputs and unit specs; successful proof jobs are reused even if sibling jobs or the aggregate failed. Missing historical commits or changed inputs are not reused. API errors fail closed. The final job records original job URLs, exact source commits, Git input objects, new/reused status, and unresolved units in an artifact and job summary. A failed proof stays failed; a corrected source push automatically retries outstanding units. Deterministic mathematical failures are not blindly retried inside a job. Infrastructure package setup gets bounded retries.

Historically, v1 returned `all-declared-units-checked`; that status is retired as an E2E success criterion. The v2 gate below requires full manuscript coverage. A reviewed manuscript-to-endpoint map and strict runner verification are required. This is a replay and closure controller, not an autonomous proof-writing agent or a local Lean installation. GitHub may cancel older pending runs under concurrency; the latest qualifying source push is the intended continuation. The receipt history scan is bounded; include explicit legacy references for older successes. Keep existing certification workflows until a migration is validated, and avoid enabling both systems for identical work.


## Full-manuscript acceptance (v2 closure)

The first shuffle pilot exposed a false success: two recovered units passed while the paper was incomplete. A replay-only subset is now a failing E2E closure, even when all scheduled jobs succeeded. The old status `all-declared-units-checked` is not a manuscript certificate.

Before scheduling manuscript E2E work, prepare the manuscript-to-declaration inventory from the actual full manuscript, identify the exact PDF/source SHA-256, and have another reviewer check the completeness and mathematical correspondence of the map. Keep the inventory separately on main at `.nightfall/coverage/<coverage-id>.json` via ordinary reviewed integration; the active replay branch cannot supply its own baseline. Do not omit unformalized claims to obtain a green result. A replay plan includes the matching `coverage_id`, exact `manuscript` title/version, and `manuscript_sha256`. Example inventory format (illustrative only):

```json
{
  "schema": "nightfall-manuscript-coverage/v1",
  "coverage_id": "example-v1",
  "manuscript": "Example v1",
  "manuscript_sha256": "<64 lowercase hex characters>",
  "review_reference": "<real review link or source record>",
  "obligations": [
    {"id": "upper", "location": "Theorem 1, upper bound", "declarations": ["Example.upper"]},
    {"id": "lower", "location": "Theorem 1, lower bound", "declarations": ["Example.lower"]}
  ]
}
```

The controller reads the inventory from the exact main commit and binds it by SHA-256. It preserves all replay receipts, even when the coverage gate fails. The final job checks each required named declaration in original successful job logs with standard axioms only; a green runner alone, a claimed declaration name, missing evidence or an absent inventory cannot close a manuscript. Existing runners should emit actual `#print axioms` evidence for the named endpoints. Missing endpoints are reported by manuscript location. Only `manuscript-e2e-certified` yields a green closure. The reviewed mapping establishes intended theorem types and scope; the controller cannot infer mathematical equivalence between prose and Lean or authenticate a review solely from a reference string. Do not treat passing engineering tests as a paper certification. Existing in-flight workflows remain at their original immutable source; do not launch duplicates solely to apply this change. Future integration should reuse original receipts and migrate only once the active run ends.


If the reviewed inventory also contains a `replay_units` array (same unit schema as the replay manifest), the planner automatically adds every omitted canonical unit. The branch cannot redefine a canonical unit's directory, inputs or declarations. It can add newly recovered legacy receipts. Missing sources or runners are reported as exact blockers, not silently dropped. The full-manuscript entry will not start an unmapped subset; ordinary research/component compiler CI remains independent. For receipt-only recovery use `receipt_only: true` with legacy references and, when necessary, exact `input_paths` to compare instead of the entire directory. Same-repository historical pull-request runs are accepted only if the original workflow explicitly checked out the PR head, the logs confirm that exact SHA, the named proof step succeeded, the source fingerprints match, and every declared endpoint has allowed-axiom output. Failed receipt-only recovery does not trigger a duplicate compile. Review the completeness of external input paths as part of the manuscript mapping.

Reserve the `nightfall/e2e-*` branch prefix for real manuscript replay plans only. Use `nightfall/certification-*` for controller engineering changes, which run PR regression tests without accidentally starting a manuscript run.


## Recover already-completed manuscripts without compilation

A manuscript inventory may include `archived_receipts`: immutable original run, job, exact job and proof-step names, source commit, workflow path and declarations, plus the original `lean_source_commit`. These are direct historical proof receipts for the specific manuscript hash, not claims about the newest working tree. The controller verifies same-repository run provenance, exact original successful job/step, checked-out source commit, actual Lean pin, and standard-axiom endpoint output. Success in one job of a failed matrix run remains valid. No controller revision, branch rename or branch deletion invalidates an immutable archived proof. A receipt-only audit is available via the controller's workflow dispatch `coverage_id` input on main; it installs no Lean and writes the original job links and missing obligations to the closure artifact. The normal planner consumes the same archive before scheduling any unit, checks other branches, and does not recompile a proof solely due to a controller revision when proof inputs are identical and original named evidence is present. The canonical inventory can be assembled from existing manuscript reviews and receipts; do not commission new formalization for already verified results solely to meet bookkeeping. A missing proof remains a failure; an unreadable receipt is an evidence recovery problem, not evidence the mathematics is false.


## Shared engine (all manuscripts)

New manuscript branches inherit a thin caller invoking the shared reusable workflow on main. The engine resolves its controller commit once for the run; source checkout stays at the exact triggering manuscript commit. Existing branches need the caller migrated once; future controller changes do not require copying scripts into them. Historical jobs keep their original names; reusable-workflow jobs use the certification prefix. Reuse recognizes either. Exact six-kernel comparator acceptance is valid named evidence when the original immutable comparator configuration lists the theorem, its axiom allowlist is standard, the original runner used the paranoid comparator and its log confirms the checked-out source and toolchain pin. This is not a substitute for checking the manuscript-to-theorem mapping. Newly supplied manuscripts can carry their exact full inventory on the certification branch until integrated on main, avoiding a separate administrative round trip. The archive-only reconciliation workflow iterates all archived inventories, not a particular manuscript. Genuine Lean proof failures still require a proof-producing agent; this engine is not itself a general theorem prover.

## Mandatory receipt-first preflight

The shared planner resolves the exact full-manuscript inventory and checks archived original receipts before it inspects replay sources or schedules Lean. A fully covered manuscript closes without a new compiler job, even if its old source branch no longer exists. A missing or incomplete manuscript mapping is reported with the missing claim locations and no misleading subset replay. The agent must finish that mapping from existing manuscript review and proof records; it is not a request for the owner to repeat authorization. For a new manuscript the reviewed inventory may be committed with the complete plan on its immutable source branch; no separate administrative merge is needed. Historical green jobs are only reused after their original named proof output or pinned comparator evidence is checked. Unrelated replay units are excluded; existing standalone research CI is unaffected. Original archive records are verified once at planning, and stale redundant archive references do not veto otherwise complete independently verified coverage. Canonical archive-only inventories are automatically reconciled on main integration, without Lean.

### Keep independent work progressing
Once the full manuscript mapping is present, missing source or receipt obligations remain explicit blockers to closure, but must never clear otherwise runnable independent jobs. Partial progress is retained as evidence for the same manuscript task, not reported as E2E success. This regression was found on Tensor Character v2.1: 14 archived jobs recovered, two newly available source units suppressed by missing future units. The shared planner now schedules those available units while retaining all missing obligations. The final gate remains unchanged.
