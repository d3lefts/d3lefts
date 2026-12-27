# The Cost of Determination

Devin J. Wright · NIGHTFALL Research · 27 December 2026 · Compact edition

This archive accompanies the 74-page volume. The main argument occupies pages 2–35. The three studies begin on pages 35, 41 and 55. Appendices A–G begin on page 66 and the references on page 72. Some sections share a page.

`results.csv` locates each of the 106 numbered results and four numbered examples in both v3 and this edition. It also gives the file and line for each statement in the included source. `sections.csv` locates every part, study, section, appendix and the bibliography in both editions.

## Reproduction

Extract the entire archive to a writable directory. With the dependencies installed, the build and checks work offline.

```bash
bash build.sh
sha256sum --check BUILT_PDF.sha256
bash verify.sh
```

The build uses a temporary directory and writes `NIGHTFALL_The_Cost_of_Determination_Compact.pdf` alongside this file. The PDF checksum identifies the reference build. A different TeX distribution or font set may produce different bytes and pagination.

The Library copy contains additional C2PA provenance metadata. Its extracted text, page images, hyperlinks and bookmarks agree with the reference build. The checksums refer to two encodings of the same volume.

| File to verify | Command |
| --- | --- |
| PDF built with the reference toolchain | `sha256sum --check BUILT_PDF.sha256` |
| Saved PDF with provenance metadata | `sha256sum --check DISTRIBUTED_PDF.sha256` |

Use a separate directory for a downloaded PDF if you also intend to build from source. Both copies have the same filename.

The verifier checks `SHA256SUMS` before running the requested stages. The complete run ends with `PASS full verification suite`. To repeat selected stages or run the permutation computation with the undefined-behavior sanitizer, use

```bash
bash verify.sh proofs catalogue
bash verify.sh intervention boundary field
CHECK_UB=1 bash verify.sh
```

The replay requires Bash, GNU core utilities, Python 3.12 or later with the packages in `requirements.txt`, a C++17 compiler and Node.js. The reference environment used Python 3.12.16, NumPy 2.3.5, SymPy 1.14.0, GCC 14.2.0, Node 24.24.0 and pdfTeX 1.40.26. The TeX package list is in `paper/layout.tex`. Use pdfLaTeX, the PSNFSS Times family (ptm, with the URW Nimbus Roman fonts), Latin Modern, the AMS packages, TikZ and the other packages listed there. The body is set at 10 pt on A4. The build makes three passes. No BibTeX step is needed.

## Statement and proof comparison

`bash verify.sh` runs `python3 compare.py` before the computational checks. The comparison can also be run separately. It reads the TeX inputs in order and checks the statements and examples against `v3-register.json`, including the 63 theorems, 24 propositions, 10 lemmas and 9 corollaries. It checks 81 proof environments, 23 proofs marked with the proof macro, 59 equation and 3 align environments, the full text of Appendices A–F, the bibliography, and the label and reference keys.

The comparison normalizes whitespace, math delimiters and the small set of typesetting commands listed in `signature`. SHA-256 identifies the resulting text. To reconstruct the register independently from a copy of the v3 source archive, pass the directory containing its main.tex as an argument.

```bash
python3 compare.py /path/to/v3/paper
```

The comparison checks the specified text. It does not certify prose outside those passages, validate the mathematical arguments or establish publication priority. The external dependencies and limits of the computational checks are recorded in `RESEARCH.md`.

## Results and evidence

`paper/main.tex` gives the order of the chapters. `graph.csv` maps the arguments to witnesses and hypotheses. Appendix G distinguishes finite searches used in proofs from examples of analytic formulas. Full paths in the third column below are relative to `verify/`.

| Sections | Mathematical content | Programs and inputs |
| --- | --- | --- |
| 1–3 and 23 | Nine labels, price proofs, complete tests and field bundles | `checks/decisions.py`, `checks/incidence.py`, `checks/transfer.py` |
| 3 | Restricted set pairs, constructions and finite bounds | `checks/private.py`, `checks/families.py`, `checks/increases.py` |
| 3.7 | Growing demand and changes in the number of proving rows | `checks/windows.py`, `checks/ratios.py` |
| 4–5 and 25 | Higher conflicts, representation and permission | `grid/checks/arity.py`, `checks/models.py` |
| 6–8 and A–B | Marginal designs, noise, exchanges, boundary tables | `grid/calculations/library/`, `checks/decisions.py`, `checks/noise.py`, `grid/boundary/` |
| 9 and C | A later operation | `grid/calculations/NIGHTFALL_20/`, `checks/calls.py` |
| 10–12 | Tensor products, phase choices and logical recovery | `checks/models.py`, `checks/memory.py` |
| 13–14 and D–E | Integral designs and polynomial collision predicates | `grid/H/`, `checks/audit.py` |
| 15–20 and 24–27 | Input laws, adaptive decisions, histories, shuffles, optimization | `checks/audit.py`, `checks/models.py`, `checks/calls.py`, `checks/shuffle.cpp`, `field/check_quantum_clock_exact.py` |
| 21–23 | Wave action, variance and consistent finite constraints | `field/one_generator.py`, `checks/shear.py`, `checks/fock.py`, `checks/transfer.py` |
| 28–38 | Material clocks, rank and curvature | `checks/clock/`, `checks/clock_check.py`, `field/curvature/` |
| 39–42 | Formal products and positive states | `field/` |

The retained outputs use the same filenames as the scripts or are identified explicitly in `verify.sh`. The 22 purchases for the announced operation are in `verify/grid/calculations/NIGHTFALL_20/evidence/purchases.csv` alongside the distinguishing supports. The input pairs and estimators are in `check/thresholds.json` and `inputs/NIGHTFALL_Future_Observation_Audit/cert.json` under the same directory.

`RESEARCH.md` identifies mathematical dependencies and the scope of the checks. `INPUTS.sha256` records the upstream sources for provenance. Those files are unnecessary for the build. `SHA256SUMS` covers all distributed files except itself, including the reference PDF checksum. The PDF is supplied separately.

