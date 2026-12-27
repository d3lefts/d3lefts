# NIGHTFALL Research · Edition 23

## Recovery, Optimization, and Certification
### A unified theory of distinguishability

Devin J. Wright · 27 December 2026 · Private research manuscript

Theorem 20 determines the largest asymptotic ratio of shortest price proofs at two consecutive demands. It also identifies the common core forced near equality. A single diagonal observable attains the asymptotic bound. Theorem 18 gives the exact five-grid law in tier two. Theorem 16 interpolates all deletion allowances at a fixed replacement budget, and Theorem 17 recovers a clean profile from a calibrated experiment on lists of proposed witnesses.

For the shortest route to the new argument open the seven-page note generated from manuscript/ratio.tex or read pages 53–58. The main text develops the preceding equivalences from weighted pair distinctions, then gives quantum, arithmetic and dynamical applications. See review23.md for proof status, earlier results, corrections and research targets.

The main study is in manuscript/Main.tex. The PDF is designed to stand alone. In the 845-page collected reader, the main study occupies pages 1–62, the arithmetic supplement 63–66 and the frozen 779-page research archive 67–845. Its 17 public records are indexed in tables/publications.csv and on page 61. In the collected reader, select a title to visit the public record and the page range to open the corresponding local manuscript. The previous volume is a frozen PDF input here. Its preprints are working copies matched by title, subject and record, with no byte-equivalence claim. This package includes the sources of the new synthesis, the arithmetic supplement and the relevant verification materials. The original source distributions of every historical work are not duplicated.

## Try the experiment

Open [NIGHTFALL_Certificate_Lab_23.html](NIGHTFALL_Certificate_Lab_23.html) in a browser. It works without a server. At demand 65 try “Drop one” and then “Hide a failure”. The first mode produces a 602-label purchase caught by the price proof. The second mode produces a 228,064-label purchase that passes all 27 price witnesses but fails one of 81 complete tests. Compare demand 289. There the price proof itself must contain all 81 tests.

The five-grid panel counts individual ordered cells of each projection at any demand in tier two. The shared core panel tests the exact binomial formula with arbitrary-precision integers. The trit panel shows how two readings allow safe exclusion.

Each dot stands for two physical states. The large tile fixes the omitted row indices in grids one and two. The small dot fixes the two omitted column indices. The selected 27 have equal column-minus-row offsets modulo three. Every pair is tested against exact joint marginal reports. No lab-copy or tomography budget is inferred.

## Replay on a local machine

Use the extracted NIGHTFALL_23 folder. The staged calculation checks expected log and table contents. Scripts create temporary files and build outputs locally. No network calls are required.

| Command | Work performed |
|---|---|
| `bash replay.sh manifest` | Check every supplied file listed in SHA256SUMS using GNU sha256sum. |
| `bash replay.sh core` | Run profile, grid, transition, proof-length and conflict experiments. Rebuild exact tables and compare the two Appendix H receipts. |
| `bash replay.sh boundary` | Repeat both C++ enumerations, integer checks, the damaged trit, the interpolation and the star tests. See boundary/README.md for a detailed specification. |
| `bash replay.sh note` | Regenerate the 7-page standalone mathematical paper from the identical result source. |
| `bash replay.sh formal` | Run Lean on the three files in lean/ and the older six price lemmas. Compare printed axioms. |
| `bash replay.sh intervention` | Recheck the future-observation prices, robustness, deliberately corrupted inputs, second deletion search and optimal purchase files. |
| `bash replay.sh lab` | Test all 1,452 menu and demand combinations with a local Chromium installation. Use CHROME_BIN to supply its path if necessary. |
| `bash replay.sh paper` | Regenerate the cover, compile twice, assemble the reader, verify text, page renderings, outlines and link targets. Outputs appear under build/. |
| `bash replay.sh all` | Run all these steps in sequence. |

Use GNU sha256sum and g++ with C++17 support. Tested with Bash, Python 3.12.16, NumPy 2.3.5, ReportLab 4.4.10, PyMuPDF 1.26.6, Node 24.24.0, Lean 4.36.0 with Std, Playwright with local Chromium, and pdfLaTeX with Latin Modern, TikZ, microtype, mathtools, tabularx, booktabs, fancyhdr and hyperref. The fonts for the cover are included with license files. No Mathlib dependency is needed by the new Lean files. The complete inherited Lean libraries and all of their toolchains are outside this archive. The manifest verifies the distributed inputs. Different local TeX and PDF libraries may change PDF bytes. The reader test compares the rebuilt pages to their actual input pages.

## Evidence map

| Claim | Files |
|---|---|
| Extremal decrease for fixed q and its stability | manuscript/ratio.tex, boundary/star.py, logs/star.log |
| Five-grid proof lengths throughout tier two | manuscript/frontiers.tex, boundary, logs/small.log, logs/enumerate.log, logs/check.log |
| Interpolation, calibrated reverse experiment | boundary/decisions.py and comparison/evidence/checks/calibration.py |
| Comparison to prior work | comparison/ holds the earlier audit and evidence, review23.md records the new work |
| Recovery, price tests, indispensable rows and realizations | checks/profile.py, lean/Distinction.lean |
| Exact two-grid endpoints and opposite weight regime | calculations/library/tables/witness_65.json, original_65.json in the same folder, transition.py, test_transition.py |
| Proof lengths over all feasible demands | checks/certificates.py, tables/two_grids.csv, tables/price_proofs.json |
| Limit beyond pairs | checks/arity.py, lean/Capacity.lean, experiment_h.md |
| Intervention prices | calculations/NIGHTFALL_20/check, the earlier witness file in inputs and its supporting tables under evidence |
| Linear products and phase checks | calculations/library/verify.py, crosscheck.py and retained/proofs.md |
| Arithmetic supplement | H/NIGHTFALL.pdf and its TeX, Markdown, code and two receipts. The delivered upstream H directory retains its original editorial note for provenance. |
| Preservation of materials | checks/reader_test.py, retained/register21.csv, tables/publications.csv |
| Assumptions, revisions and review targets | review.md, preregister.md, logs/ |

The two-grid table of proof counts is indexed by q, starting at 1. The last two columns count ordinary clauses or maximal failing purchases. Read them as arbitrary-precision integers. The enormous counts are mathematical cardinalities. The computer need never enumerate every failing purchase.

## Credits and status

AI assistance contributed to proof development, drafting, code, tests and assembly. Older works retain their individual acknowledgments. The new mathematics is an author-side research draft. Independent reproduction by separate programs is useful evidence and does not constitute an external referee report. There is no claim of independent acceptance, priority or exhaustive formalization. No public release is implied.

