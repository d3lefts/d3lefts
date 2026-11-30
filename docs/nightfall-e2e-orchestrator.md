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

Every qualifying branch push starts the controller. Independent units are replayed in parallel (up to four) without fail-fast; the original pinned runner remains responsible for checking theorem types and axioms. Up to 100 recent controller runs on that branch are searched for identical inputs and unit specs; successful proof jobs are reused even if sibling jobs or the aggregate failed. Missing historical commits or changed inputs are not reused. API errors fail closed. The final job records original job URLs, exact source commits, Git input objects, new/reused status, and unresolved units in an artifact and job summary. A failed proof stays failed; a corrected source push automatically retries outstanding units. Deterministic mathematical failures are not blindly retried inside a job. Infrastructure package setup gets bounded retries.

The final status is deliberately `all-declared-units-checked`, not an automatic claim of manuscript-wide formal coverage. A reviewed manuscript-to-endpoint map and strict runner verification remain required. This is a replay and closure controller, not an autonomous proof-writing agent or a local Lean installation. GitHub may cancel older pending runs under concurrency; the latest qualifying source push is the intended continuation. The receipt history scan is bounded; include explicit legacy references for older successes. Keep existing certification workflows until a migration is validated, and avoid enabling both systems for identical work.
