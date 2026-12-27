# Perfect Mondrian partition — source intake and independent finite check
**Intake:** 2026-12-17, user-provided link (archived user intake).
**Primary artifact:** Ho Kim, [PerfectMondrian/Final.lean](https://github.com/skyho0526/perfect-mondrian-partition/blob/17e4caa35884f07043b6e4f767c47334f754e091/PerfectMondrian/Final.lean), immutable commit 17e4caa35884f07043b6e4f767c47334f754e091 (2026-12-12). Related NIGHTFALL coverage: December 22 reconciliation, TRANSFER_LEDGER.md, T5.

The source gives 42 equal-area rectangles tiling a square whose rectangles have pairwise distinct squared diameters. Its Lean theorem aux_op_R1 establishes the construction using a finite grid check. The current audit retrieved the pinned source and independently parsed the literal exampleRects coordinates into integer intervals, then checked their bounds, positivity, areas, squared diameters and elementary grid coverage with exact BigInt arithmetic.

| Quantity | Independent result |
|---|---:|
| Number of rectangles | 42 |
| Square side | 1366041600 |
| Common area | 44430229831680000 |
| Total area (also square area) | 1866069652930560000 |
| Distinct squared diameters | 42 |
| Elementary grid cells | 462 (22 × 21) |
| Uncovered / overlapping cells | 0 / 0 |

Procedure: sort and deduplicate x and y endpoints, enumerate consecutive coordinate pairs, and count the rectangles containing each elementary open cell, requiring exactly one. Together with closed rectangle boundaries, this verifies coverage and interior disjointness. Negative controls: removing the first rectangle exposed 12 uncovered cells; adding a duplicate created 12 doubly covered cells and failed the distinctness test. This was a fresh independent finite witness check, not a fresh Lean replay, minimality proof, or global priority determination.

Transfer: positive rescaling preserves tiling and diameter distinctness; taking a Cartesian product with a common interval (or common box) preserves equal volumes, coverage and pairwise distinct squared diameters by adding the same squared side lengths. These elementary consequences illustrate reusable exact coverage and distinguishability certificates; they do not establish a new general theorem about minimal perfect Mondrian partitions.
