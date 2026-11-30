# Compiler v2 Mathlib-backed pilot v0.1

Baseline: prior six-mode fixture run https://github.com/d3lefts/d3lefts/actions/runs/46361072477 (all steps success). This is a new, deliberately elementary engineering fixture, not a new mathematical result or previously certified manuscript. Challenge and solution are separately specified but not independently authored; no independent human review claimed.

Question: can an unchanged pinned Mathlib environment support native incremental Lake builds, meaningful dependency invalidation, and sandboxed multi-kernel statement comparison? Use a small real inequality with a local imported lemma. Fetch only the Mathlib module and its transitive upstream cache. No whole-Mathlib source build, no shared research cache writes, no local installation. One disposable hosted runner, 35-minute limit. Stop on any failed pin, sandbox, build, or comparator. No production change.

Predictions: cold and warm solution builds pass; incompatible Core theorem replacement causes downstream build failure; restore exact bytes, rebuild, then Comparator accepts all six modes. The three standard axioms are the only permitted ones. Log command wall time and maximum RSS (GNU time's per-command metric, not aggregate VM peak), runner resources, installed dependency revisions and source hashes. This is a small calibration, not evidence of production-scale throughput or a matched old-workflow benchmark. Native Lake incremental dependency tracking is preferred to bespoke module key lists. If kernel costs dominate, evaluate publication-only multi-kernel checks rather than requiring them on every edit.

The pinned upstream manifest is incorporated with inherited dependencies and the exact Mathlib commit. Verify package Git HEADs and clean tracked sources before trusting the local environment. Cache acquisition uses the standard Mathlib cache client with the selected import, not a custom object cache.

Next gate: review the hosted receipts and then choose one actual new research target for a matched comparison; no historical paper rebuilds. Production workflows and locks remain untouched until separate review.

Upstream: https://github.com/leanprover-community/mathlib4/blob/9d581dfff2e41de989072ea63abf3daf69311520/Cache/README.md and https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/lake/Lake/CLI/Check.lean .
