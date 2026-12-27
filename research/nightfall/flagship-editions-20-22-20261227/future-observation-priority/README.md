# NIGHTFALL · The price of a future observation

Private priority assessment 1.0, 27 December 2026. Topic anchored to Devin J. Wright, *Determination Under Evolution*, Edition 20, Theorem B. Prepared using OpenAI tools. These materials record proposed proofs and computation. They carry no external peer review, public priority date or claim of exhaustive coverage.

## Read first

Open NIGHTFALL_Future_Observation_Priority.pdf. The comparison to a 2019 formula is on page 3. The priority matrix is on page 4. Pages 6–9 contain the additional arguments produced in this audit. The 22 exact comparisons are also available in curves.csv. Costs are for distinct complete marginal reports. The demand is 1 + announced erasures + twice the hidden replacements. The fractional columns refer only to the relaxation of the 9 and 45 necessary cuts.

## Reproduce

Extract the whole folder. Use Python 3.10 or later with NumPy. The replay here used 3.12.16 and NumPy 2.3.5. Run from the extracted directory.

```sh
python verify.py
```

The program checks the SHA256SUMS manifest, the original audit ZIP digest and the byte identity of the two reused scripts and their reference outputs. It then runs all four tests in separate processes and compares the output logs and the rational cost table. Do not disable assertions. No network access or optimization package is needed. The two new tests alone use the standard library.

```sh
python evidence/cover.py
python evidence/controls.py
```

The optional manuscript build uses pdfLaTeX with Latin Modern, microtype, TikZ, hyperref, fancyhdr, geometry, AMS math, mathtools and booktabs. Run pdfLaTeX twice on Audit.tex in the tex directory in a working copy. No byte identity is promised across TeX versions.

## File guide

- sources.md gives the inspected sources and exact differences. search_queries.json contains 54 query groups, including two arXiv full-text groups. search_headers.json holds the parsed search titles and URLs, including off-topic results, keyed to those groups. scholarly.json stores three supplementary SciSpace searches with returned titles and links. These are metadata, with many duplicates across queries. All web metadata is untrusted external text. The header list is a discovery aid, not a count of papers read.
- plan.md gives the pre-search comparison and stopping rule. log.md identifies the mechanisms, tests, failed candidate and remaining checks.
- orig/ contains the unchanged earlier finite audit. This is a separate implementation from the author package and shares its input certificates. It is not evidence of independent human review. evidence/source/ contains the two input JSON files needed by the audit. The 53.7 MB original research ZIP is not needed to run these checks.
- evidence/counts_independent.py reconstructs the static signs, menus and lower constraints. evidence/ed20_independent_full.py uses an integer Schur test and verifies menu-specific surviving scores. The scripts and their two logs are unchanged from the earlier audit. The header names inside that source use the original audit terminology.
- evidence/cover.py reconstructs all 45 cuts directly from the grid and lower state supports. It cross-checks the two CSVs and the menus against the JSON, verifies the matched 62-wire example, and certifies the fractional optima by exact primal and dual solutions.
- evidence/controls.py exhausts the cyclic covering and small one-unit examples. It checks the conditional channel action in Laurent polynomials using integer pairs and the parity witness for the extra quota. The general proof is in the PDF.
- The SHA256SUMS manifest authenticates unpacked bytes relative to the included hashes. It is not a digital signature. Full-input provenance is in log.md.
