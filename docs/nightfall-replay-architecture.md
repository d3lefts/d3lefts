# NIGHTFALL replay architecture, revision 2

Canonical workflow: `.github/workflows/nightfall-certify.yml`. The reviewed endpoint inventory and compiler lock remain authoritative. Neither a green job nor a module artifact alone is a manuscript certificate.

## Modes

| Mode | Operation | Guarantee |
| --- | --- | --- |
| Diagnostics | Cached development compilation and endpoint check | No kernel receipt |
| Cold receipt | One fresh source compilation per dependency; independent kernel check; exact typed audit | Source rebuild and fresh kernel verification |
| Distributed receipt | Ancestor-closed shards compile original source; final assembly validates and transports objects, rebuilds mismatched dependencies, independently checks every local module and audits endpoints | Source-built same-run objects plus fresh final kernel verification |
| Prior-object receipt | Recover authenticated artifact from an eligible original successful workflow, match source keys and actual import object identities, independently check all terms, compile missing modules and audit endpoints | Fresh kernel verification, not a cold source rebuild |

Across different commits, prior-object reuse requires a complete locked statement model. Every module in that model is re-elaborated from current source. Named-only certificates cannot cross commits using this mode.

## Running

On `cert/**` branches, commit a selector at `.nightfall/certify.json`:

```json
{"inventory":".nightfall/coverage/example.json","mode":"receipt","distribution":"auto"}
```

Replace the example with an existing reviewed inventory. Distribution defaults to auto (eight lanes when the project's Lean-file count reaches 128); use `single` or `distributed` explicitly when appropriate. Workflow dispatch provides equivalent choices. PRs exercise the typed compiler smoke unit rather than redundantly rebuilding a selected large manuscript.

For a prior-object receipt, set `reuse_run_id` in the selector or workflow-dispatch input to the original successful eligible run ID, and leave distribution auto or single. Prior objects come from the workflow's own authenticated `nightfall-reusable-objects` artifact (30-day retention). The runner checks repository, workflow, event, success, original commit, exact compiler/engine bytes and artifact SHA-256. It then checks the local source keys, dependency-object identities and every actual Lean object/sidecar. Corruption is fatal; an unmatched source/dependency is rebuilt.

## Scheduling and recovery

The dependency scheduler prioritizes longest downstream chains, with up to four processes per runner, each using one Lean thread. An ancestor-closed fanout keeps final join modules on the assembly runner. Shared ancestors may be compiled by several lanes; final assembly deduplicates exact matching objects. Different dependency object bytes force recompilation, never a silent import substitution.

Use GitHub Actions' rerun-failed-jobs facility to preserve the successful shard artifacts of the same run. Shards have unique lane names, immutable run/commit/selection bindings and no manuscript receipt. A failed or missing shard cannot yield a distributed receipt. Completed-run object export supports cross-manuscript reuse where identities match. Partial work within a failed shard is not currently resumable at module granularity; diagnostics retain their separate development cache.

## Evidence and limitations

Keep the original kernel receipt, named-axiom log, frozen statement identity, source closure, module evidence, replay metrics and artifact provenance. Standard permitted axioms and manuscript semantic sign-off policy are unchanged. A fresh kernel check does not itself prove novelty, manuscript-to-formal-model correspondence or independent peer review.

Measure full workflow wall time (including setup, transfers and final checking), CPU work, cache hits and peak memory against the original serial cold run. A 10x speedup is a target, not a measured result. Large fanout performance, artifact size limits and non-deterministic object bytes must be tested on a representative large manuscript. Prior-object reuse is explicit rather than silently substituting for a requested cold rebuild.
