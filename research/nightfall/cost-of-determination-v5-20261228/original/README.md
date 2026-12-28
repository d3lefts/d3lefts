# The Cost of Determination

Devin J. Wright · NIGHTFALL Research · 27 December 2026 · v5

The single 144-page volume opens with the title page, abstract and two contents pages. Parts I–V occupy pp. 5–69. The three studies begin on pp. 70, 80 and 105. Appendices A–G occupy pp. 125–138. The bibliography begins on p. 139.

`results.csv` gives the source location, page and normalized text hash of each of the 110 numbered results and four examples. Page columns also locate the earlier versions where a statement existed. `sections.csv` records all 59 contents entries across four editions.

## Reproduction

Extract the entire archive to a writable directory. With the dependencies installed, the build and checks work offline.

```bash
bash build.sh
sha256sum --check BUILT_PDF.sha256
bash verify.sh
```

The build uses a temporary directory and writes `NIGHTFALL_The_Cost_of_Determination_v5.pdf` alongside this file. The PDF checksum identifies the reference build. A different TeX distribution or font set may produce different bytes and pagination.

The Library copy contains additional C2PA provenance metadata. Its extracted text, page images, hyperlinks and bookmarks agree with the reference build. The checksums refer to two encodings of the same volume.

| File to verify | Command |
| --- | --- |
| PDF built with the reference toolchain | `sha256sum --check BUILT_PDF.sha256` |
| Saved PDF with provenance metadata | `sha256sum --check DISTRIBUTED_PDF.sha256` |

Use a separate directory for a downloaded PDF if you also intend to build from source. Both copies have the same filename.

The verifier checks `SHA256SUMS` before running the requested stages. The complete run ends with `PASS full verification suite`. To repeat selected stages or run the permutation computation with the undefined-behavior sanitizer, use

```bash
bash verify.sh proofs catalogue
bash verify.sh intervention boundary field extensions
CHECK_UB=1 bash verify.sh
```

The replay requires Bash, GNU core utilities, Python 3.12 or later with the packages in `requirements.txt`, a C++17 compiler and Node.js. The reference environment used Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0, GCC 14.2.0, Node 24.24.0 and pdfTeX 1.40.26. The TeX package list is in `paper/layout.tex`. Use pdfLaTeX, the PSNFSS mathpazo package and its URW Palladio and Pazo Math fonts, Latin Modern, the AMS packages, TikZ and the other packages listed there. The body is set at 11 pt on A4. The build makes three passes. No BibTeX step is needed.

## Statement and proof comparison

`bash verify.sh` first checks the manifest and runs `python3 compare.py`. The v5 register includes 64 theorems, 25 propositions, ten lemmas and eleven corollaries, along with four examples, 85 proof environments, 23 manual proof passages, 59 equation environments, three align environments, the full text of Appendices A–F, the bibliography and the label keys. The signature function normalizes whitespace, math delimiters and the listed typesetting commands. Hash agreement checks text. Mathematical validity requires separate analysis.

The v4 register was extracted from the earlier source. All 110 of its entries retain their types and numbers. The statements with adjusted assumptions are 2.7, 2.8, 7.1, 7.3, 7.4 and 23.1. The additional entries are 3.8, 23.3, 23.4 and 42.2. To check the baseline against a separate extraction of v4, run

```bash
python3 compare.py /path/to/v4/paper
```

## Additional exact checks

`bash verify.sh extensions` runs the finite layer, two-candidate, coverage, quartet, scalar bracket, additional finite example, second shuffle and matching checks. It works both as a separate stage and after `boundary`. All 132 files under the earlier `verify/` tree are retained byte for byte.

The number-field estimate used in Section 14 is imported. The following optional command also checks the two cited upstream source blobs against the supplied copy of the pinned revision. Set the path to the root of the checkout. The exact commit and source paths appear in `RESEARCH.md`.

```bash
ABC_LEAN_SOURCE=/absolute/path/to/abc-lean bash verify.sh extensions
```

The optional comparison checks source text only. Neither command compiles the upstream Lean project. All other checks in the six stages run without this path.

## Results and evidence

`paper/main.tex` gives the order of the chapters. `graph.csv` maps the arguments to witnesses and hypotheses. Appendix G distinguishes finite searches used in proofs from examples of analytic formulas. Full paths in the third column below are relative to `verify/`.

| Sections | Mathematical content | Programs and inputs |
| --- | --- | --- |
| 1–3 and 23 | Nine labels, price proofs, complete tests and field bundles | `checks/decisions.py`, `checks/incidence.py`, `checks/transfer.py`, `extensions/coverage-rank-bundling.js` |
| 3 | Restricted set pairs, constructions and finite bounds | `checks/private.py`, `checks/families.py`, `checks/increases.py` |
| 3.6–3.8 | Growing demand and changes in the number of proving rows | `checks/windows.py`, `checks/ratios.py`, `extensions/layers.py`, `extensions/growing-demand-envelope.js` |
| 4–5 and 25 | Higher conflicts, representation and permission | `grid/checks/arity.py`, `checks/models.py` |
| 6–8 and A–B | Marginal designs, noise, exchanges, boundary tables | `grid/calculations/library/`, `checks/decisions.py`, `checks/noise.py`, `grid/boundary/`, `extensions/matchings.csv` |
| 9 and C | A later operation | `grid/calculations/NIGHTFALL_20/`, `checks/calls.py` |
| 10–12 | Tensor products, phase choices and logical recovery | `checks/models.py`, `checks/memory.py` |
| 13–14 and D–E | Integral designs and polynomial collision predicates | `grid/H/`, `checks/audit.py` |
| 15–20 and 24–27 | Input laws, adaptive decisions, histories, shuffles, optimization | `checks/audit.py`, `checks/models.py`, `checks/calls.py`, `checks/shuffle.cpp`, `extensions/shuffle_counts.cpp`, `field/check_quantum_clock_exact.py` |
| 21–23 | Wave action, variance and consistent finite constraints | `field/one_generator.py`, `checks/shear.py`, `checks/fock.py`, `checks/transfer.py`, `extensions/coverage-rank-bundling.js` |
| 28–38 | Material clocks, rank and curvature | `checks/clock/`, `checks/clock_check.py`, `field/curvature/` |
| 39–42 | Formal products and positive states | `field/`, `extensions/brackets.py` |

The retained outputs use the same filenames as the scripts or are identified explicitly in `verify.sh`. The 22 purchases for the announced operation are in `verify/grid/calculations/NIGHTFALL_20/evidence/purchases.csv` alongside the distinguishing supports. The input pairs and estimators are in `check/thresholds.json` and `inputs/NIGHTFALL_Future_Observation_Audit/cert.json` under the same directory.

`RESEARCH.md` identifies mathematical dependencies and the scope of the checks. `INPUTS.sha256` records the upstream sources for provenance. Those files are unnecessary for the build. `SHA256SUMS` covers all distributed files except itself, including the reference PDF checksum. The PDF is supplied separately.

