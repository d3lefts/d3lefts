# Agent workflow contract

This file specifies the future harness interfaces; it is not yet an autonomous agent.

1. **Recover:** read the released problem statement, schemas, checker and public instances from pinned official sources. Hash inputs, record rights, version and time class. Do not ingest hidden instances or private feedback into training.
2. **Represent:** identify variables, feasible domain, objective direction, invariants, symmetry, decomposable structure, resource budget and meaningful baselines. Register a versioned problem log.
3. **Engine A:** generate a feasible baseline first, then portfolio candidates (greedy/repair, exact MIP/CP where tractable, decomposition, large-neighborhood search, dynamic programming, stochastic search). Each candidate gets immutable code and generation provenance. Track time/seed and operator family.
4. **Engine B:** freeze an audit design before inspecting candidates: separate checker, independent small-instance exact enumerator where applicable, infeasible/edge controls, objective recomputation, held-out generated instances. Prefer official checker for eligibility, distinct checker for finding model/implementation errors. Do not label same-author checks independent review.
5. **Evaluate:** test on all public instances including the alphabetically first; use the official Docker environment and enough reserve to exit cleanly. Validate before comparing objectives, failure rate, measured runtime and scaling. Select robust candidates rather than optimize visible benchmark score.
6. **Improve:** keep feasible incumbents, assign deterministic seeds, compare multiple operators at fixed budgets; investigate structural transitions after stagnation. Record failed hypotheses, not only wins.
7. **Transfer:** preserve problem → representation → mechanism → operator → candidate → check → limitation → transfer edges. Encode repeatable manual Stage 1 interventions as agent rules/operators with trigger and validation, not as one-off edits.
8. **Archive:** retain source/instance/checker hashes, exact invocation, image and dependency versions, measurements and failure modes. Package only reviewed files and compare exported hash with approval. No upload here.

Stage 2 target: autonomous generation, isolated testing, failure diagnosis, candidate regeneration and selection within a bounded budget. Integrate this loop with the official starter's documented `find_algorithm(problem, tools, settings)` entry point after reviewing the pinned upstream source. Model credentials remain outside submitted solvers. No claim of completed autonomous evaluation until blind end-to-end trials and actual Stage 2 procedures are satisfied.
