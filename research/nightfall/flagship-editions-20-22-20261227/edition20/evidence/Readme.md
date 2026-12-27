# Evidence register

26 December 2026 · NIGHTFALL · edition 20

This directory contains the saved outputs of the checks run for this edition. Status is internal review pending an independent mathematical reading. The main computational contribution is the price proof on pages 12–16 and the stability bounds on page 37.

| Command from the package root | Receipt or result |
| --- | --- |
| python3 restore.py | inputs.log for the five inner manifests. The outer manifest is checked when the released package is present. |
| bash replay.sh core | price.log, negative.log, direct.log and stability.log. Also regenerates and compares both CSV files. |
| bash replay.sh second | second.log, using characteristic polynomials and actual-menu branching. |
| bash replay.sh price-lean | price_lean.log, six arithmetic statements and their axiom sets. |
| bash replay.sh build | assembly.log, 484 pages, 526 bookmarks, 2,804 internal links and 329 external destinations reproduced in the reader. This verifies link preservation and page targets. Remote sites were not crawled for availability. |
| bash replay.sh lab | lab.log, all 22 boundary cases and narrow viewport checks. |
| bash replay.sh quick | future.log, square.log, basis.log |
| bash replay.sh finite | structural.log, phase.log, composition.log, regenerated.log |
| bash replay.sh physics | physics.log. The full default nine-program set passed 249 checks. Both physics PDFs rebuilt byte-for-byte. |
| bash replay.sh lean | basis_lean.log, gate_lean.log and collection_lean.log. These projects cover selected steps. |
| bash inputs/NIGHTFALL_19/replay.sh --selection-lean --exhibit --browser | extra.log. The inherited square lab also ran in Chromium. |

Local toolchain included Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0, CVXPY 1.10.0, PyMuPDF 1.26.6, ReportLab 4.4.10, Playwright 1.62.0, Chromium 143.0.7499.0, GNU C++ 14.2.0, Lean 4.36.0 with the matching Mathlib for the inherited proofs, and pdfTeX 1.40.26 with Latin Modern. The initial physics attempt lacked CVXPY. The successful run used the existing solver dependencies and repeated the suite from its start. The machine's front-end Chromium command lacked its binary. The successful browser tests selected the working Chromium headless executable explicitly. The optional GRID=24 run was outside this replay.

The 403,200 minor checks include four reused upper scores and 100 additional upper scores together with the new lower envelope. The direct partial traces work in the computational basis without the spectator block reduction. The two full price verifiers use different mathematics and code, with common witness data. The three checks do not constitute three independent referees.
