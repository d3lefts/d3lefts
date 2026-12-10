# Replay repair 2026-12-10

Failed run: https://github.com/d3lefts/d3lefts/actions/runs/48488241493, receipt job 148952463146.

Compiler lock, import preflight, and Statements, CorrectedStatements, CoreStatements and CorrectedProof kernel checks passed. CoreProof.lean:23:48 failed on rewriting a lambda application in the subtype equality. Repair uses explicit beta reduction via change and congrArg for list append after rewriting the two transcript decompositions. No statement or compiler lock changed. This is a source-level repair, not a workflow defect. Prior successful 6.6 receipt preserved. Full manuscript remains unformalized.
