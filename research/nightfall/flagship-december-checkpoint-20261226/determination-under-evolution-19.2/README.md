# NIGHTFALL · Determination Under Evolution

**Devin J. Wright · Collected research edition 19.2 · 26 December 2026**

## Where to begin

Start with **NIGHTFALL_Research_Brief.pdf** for the two-page introduction. The shortest mathematical route is the 20-page **The_Price_of_a_Missing_Correlation.pdf**. Its first eleven pages derive the nine-site prediction guarantee, separable witnesses and optimal layouts. The remaining nine pages ask how to buy that guarantee as cheaply as possible.

**Theorem 8** on pages 12–13 (reader 28–29) connects three descriptions of the minimum cost. A fixed menu must support an accurate prediction rule, carry a qualifying affine score and separate every pair of states whose target gap exceeds twice the error budget. The affine equivalence uses a compact convex joint image and bounded errors with admissible common midpoints. All optimal scores participate in the search. Page 14 gives a rank bound, two controls and a noncommuting example.

**NIGHTFALL optimizes its own design** on pages 15–17 (reader 31–33). Starting from Study 08 and the error curve in Study 00, request the three marginal matrices on pairs of full rows. For the specified target these match all 478 eligible reports. Below a per-matrix trace-distance allowance of 1/3, three is the sharp minimum at unit prices. The lower bound uses three pairs of states with disjoint sets of separating reports. There are two optimal patterns and 128 literal triples. At saturation a constant alone suffices.

**Theorem 11 and Corollary 12** on pages 18–19 (reader 34–35) cover announced losses and undetected replacements. Open panel 05 of the exhibit to vary prices and failures. Guide pages 13–14 carry the selection rule from the square to the material clocks in Study 10. Pages 15–16 and **Evidence/Three_questions.tsv** organize the studies by observation, optimization and certification. This classification places no bound of three on the number of observations in a general problem.

Open **NIGHTFALL_Determination_Under_Evolution_19.pdf** for the complete searchable reader. Page 3 links to each source and a suggested first proof. The lower navigation strip on every study page returns to that index. A PDF viewer with bookmarks and internal links is helpful. The common page numbers include the introductory sequence.

| Reader pages | Document |
|---|---|
| 1–16 | Guide and research brief |
| 17–36 | 00 · The Price of a Missing Correlation |
| 37–123 | 01 · A Structural Theory of Observation, Optimization and Certification |
| 124–166 | 02 · A Structural Theory of Optimization and Certification |
| 167–177 | 03 · Effective Finite Structural Classification |
| 178–226 | 04 · The Calculus of Structure |
| 227–270 | 05 · A Structural Theory of Recoverability |
| 271–285 | 06 · (Now You See Me) Now You Don't |
| 286–318 | 07 · Branch to Find, Magic to Hide |
| 319–330 | 08 · Geometry Before Coherence |
| 331–339 | 09 · Spatial Motion and a Single Wave Generator |
| 340–430 | 10 · Conditional Realism, version 18 |

The filenames keep the collection number 19. The current revision is 19.2. Study 10 keeps its original version 18 numbering. Studies 09 and 10 share the sharp-time argument. Some earlier finite results recur in Study 01. These inclusions allow complete papers to be read independently. They are not additional independent discoveries or replications.

## What is included

* **Exhibit/NIGHTFALL_Nine_Sites.html** runs locally in a modern browser without a network connection. Select any of 512 regions, vary the state promise or change the measurement layout. The sliders display exact fractions on the supplied grid. The theorem covers the continuous intervals.
* **Research_statement.md** gives a suggested research citation, public summary and questions for a specialist panel. It is a private working document.
* **Evidence/Claim_index.tsv** maps 36 results and comparisons to their local and collected PDF pages. **Evidence/Study_index.tsv** records study identifiers, PDF filenames and SHA-256 values. **Evidence/Research_log.md** and **Evidence/Research_update.md** separate the initial test design from its first extension, results and limitations. **Evidence/Revision_19_1.md** records the earlier study of layouts and separability. **Evidence/Revision_19_2.md** records the selection theorem, audit, price calculation and transfer to clocks. Earlier logs keep the page numbers of their own editions.
* **Archive/** preserves the 37 files covered by the supplied discovery manifest plus that manifest, including the ten papers, six proof ZIPs, comparison notes, original dossier and research registry. **Evidence/Original_Standalone.pdf** preserves the separate upload. The guide and note are new to this edition.
* **Lineage/** adds three earlier reading copies and the 25 December source and verification companion. Its earlier scope and version labels are historical. For the current material-clock and positivity claims consult Studies 09 and 10.
* **Checks/** contains the new checks. **Source/** contains the typesetting and assembly sources. The guide PDF inside Source is an assembly intermediate. Its link markers are resolved into internal destinations in the finished reader. Use the top-level reader for navigation.

## Reproduction

Start in the extracted directory. The quick check requires Bash, sha256sum and Python 3.10 or later. It reads the complete file manifest and runs the rational calculation, the independent sign-basis check and the 32,768-layout test at two error levels. It also compares exact primal and dual calculations, verifies the price and reliability counts and checks finite instances of the clock rank test. It uses no network access.

    bash replay.sh --quick

Optional checks can be run separately. Use an isolated environment for the original research programs.

    bash replay.sh --reader
    bash replay.sh --exhibit
    bash replay.sh --browser
    bash replay.sh --build
    bash replay.sh --finite
    bash replay.sh --physics
    bash replay.sh --selection-lean
    bash replay.sh --kernel

| Option | Inputs and behavior |
|---|---|
| --reader | PyMuPDF 1.26.6. Rechecks nested sources, page text and link targets. External URLs are preserved. Reachability is outside this check. |
| --exhibit | Node.js 24.24.0. Runs the interactive arithmetic with a small DOM test double. |
| --browser | Python Playwright 1.62.0 with a Chromium binary. Set CHROME_BIN to the executable path when needed. All tests read only the local HTML file. |
| --build | TeX Live with pdfLaTeX, Latin Modern, TikZ, microtype, fancyhdr, hyperref, amsmath, mathtools, booktabs and tabularx, plus PyMuPDF. Set REBUILD_TO to an absolute directory to keep the rebuilt PDFs. The delivered reader was built with pdfTeX 1.40.26. Other font and engine versions may change the bytes. |
| --finite | Python 3.12, SymPy 1.14.0 and Node.js. Replays the 14 groups, the separate recoverability example and the standalone optimization checks. Counts overlap. |
| --physics | Run in the Python environment specified in the nested v18 requirements, with CVXPY available. Includes the source rebuild, core and default numerical suite. Check the nested README for optional finer-grid or figure generation. |
| --selection-lean | Compiles the two Study 00 files, NineSites.lean and ReportSelection.lean, with the Lean and Mathlib setup in the following row. |
| --kernel | Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 on LEAN_PATH. With that mathlib already set up, run the script under its lake env or use absolute paths to its built libraries. The direct driver compiles only the two audit dependency trees plus the separate v18 audit and both Study 00 files. |

## How to interpret the evidence

The mathematical proofs and their inputs are in the papers. The code verifies specific finite calculations and scalar consequences. The two structure inventories have 253 and 300 named declarations, the v18 audit has 101, and the two Study 00 files have 13 and 5 named lemmas. The five selection lemmas take fixed-menu soundness and attainment as inputs where needed. The analytic duality argument on page 13 remains a written proof. The inventory counts are given separately because they measure different things. No complete formalization of the physics, distribution theory, state-extension arguments or new quantum reduction is claimed. See the explicit boundaries in the claim index, each original source and Study 10, Appendix D.

The nine-site and selection calculations, both Study 00 Lean files, the reader, a clean PDF build and the exhibit were replayed for this revision. The earlier physics, finite-study and structure receipts are carried forward from edition 19.0.

The nine default physics programs reported 249 passes and zero failures across the initial and resumed runs. The first run stopped at the CVXPY import. The final six programs ran with CVXPY 1.10.0 in a fresh copy. The optional fine grid was outside this replay.

The new note has a written derivation and computational checks and awaits independent specialist review. The prior-art notes are dated comparisons. They confer no endorsement or exclusive priority. Kintali and Pei are credited for their external work. The collection neither claims their results nor reports a fresh replay of Pei's formalization.

The earlier source files retain their authorship, citations and notices. Devin J. Wright is the author of the NIGHTFALL research program. AI assistance contributed to derivation, coding, formalization, writing, checking and production of this edition. This is a private research package. No prize application, publication or external submission has been made as part of this compilation.
