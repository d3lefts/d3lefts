# NIGHTFALL · Determination Under Evolution
## The Price of a Future Observation

Devin J. Wright · Research edition 20 · 26 December 2026

**Where to begin.** Open the 40-page monograph in `volumes/`. The design problem starts on page 4, the square on page 8 and the main new result on page 12. The worked acquisition and its matching destructive example are on page 16. Page 37 gives the positive-noise margin. The 484-page complete reader has the same opening followed by Studies 00 through 10 and supplements A and B. The contents on page 3 and the proof index on page 40 are clickable in the complete reader. The lower edge of every study page returns to that index.

**Run the experiment.** Open `lab/NIGHTFALL_Observation_Lab_20.html` locally with JavaScript enabled. Six announced losses require 21 distinct regions for the fixed question and 25 when the controller can specify one later call. Select “Lose q − 1”, then “Lose q”, then restore one tile. The full set of 73 programs returns. The lab computes from 45 input-pair tests and transported supports of the verified estimators. It displays a third, inconclusive result if a user-selected damage pattern defeats all listed scores but no lower witness applies. It requires no network, accounts or upload. Two earlier offline exhibits and the 3D model are also in `lab/`.

### Main result and evidence

The price counts distinct input density matrices supplied exactly by region, with errors described explicitly in the text. The experiment allows arbitrary nine-qubit input states. The program is the identity or one ordered pair call with known unit phase. Its outcome is forgotten. The predictor buys the fixed record first, learns the program second and forecasts a real expectation. Sampling cost, decoder runtime, channel use and coherent recovery are separate resources.

| File | Purpose |
| --- | --- |
| `evidence/purchases.csv` | The 22 optimal menus for one later choice and one critical deletion per menu. Digits in each site string are site numbers from 1 to 9. |
| `evidence/separating_sets.csv` | Nine static and 36 dynamic state-pair tests. Column three gives a rectangle or the images of sites 1 through 9 under a grid permutation. |
| `evidence/Claim_index.tsv` | 48 claims with source locators and newly calculated global reader pages. Three legacy guide entries point into the archived edition. |
| `evidence/Study_index.tsv` | Source PDF hashes and the exact opening page for each work. |
| `check/thresholds.json` | Integer lower witness, 100 additional upper witnesses and all 22 menus. The other four scores come from the preserved Future Observation archive. |
| `check/verify.py` | Standard-library separation, determinant, capacity, symmetry and score-survival checks. |
| `check/second.py` | Separately written parity, characteristic-polynomial and branching implementation. It reuses the same witness data. |
| `check/computational.py` | Direct 512-dimensional traces and scored Kraus outputs for both worked placements. |
| `check/negative.py`, `check/stability.py` | Six damaged-certificate controls and rational noise margins. |
| `check/Price.lean` | Six selected formal lemmas using Lean 4.36.0 and Std. See the scope below. |
| `protocol.md`, `Research.md` | Initial test plan, methods, discovery history, limitations and next falsification tests. |
| `paper/`, `assemble.py`, `lab/experiment.tpl` | Editable source, vector cover with font licenses, reader builder and interaction template. |
| `originals/` | Five unmodified source packages, including the previous collected edition, comparison audit and earlier proof projects. |

### Reproduce

Run the following from the extracted package root. Nothing here installs software or needs online services. Never run a third-party archive without reviewing its code.

    python3 restore.py
    bash replay.sh core
    bash replay.sh second
    bash replay.sh price-lean
    bash replay.sh build
    bash replay.sh lab

The first command checks the outer manifest when present, unpacks five source archives under `inputs/` and verifies 286 archived checksum entries. Subsequent runs reject differing existing input files. The command `bash replay.sh` defaults to `core`, uses only Bash, diff and Python 3.10 or later, and compares output to the saved logs. To regenerate the two CSV files in a work directory after restoring the inputs, run `python3 check/table.py`.

- The second check needs NumPy. The initial small complex integer arrays are exact at the supplied magnitudes. Newton's identities run on unbounded Python integers. The primary implementation uses integer pairs throughout.
- The Lean command needs Lean 4.36.0 and Std. The separate inherited projects can additionally require the matching Mathlib cache on LEAN_PATH.
- The book build uses pdfLaTeX with Latin Modern, microtype, TikZ, hyperref, fancyhdr, booktabs, mathtools and tabularx, then PyMuPDF 1.26.6. The script rebuilds in a separate directory and checks page numbers, destination links and text preservation. The supplied cover is a PDF. For optional regeneration, run `python3 art.py` in a working copy of `paper/` with ReportLab installed. Fonts are included under the OFL.
- The lab replay rebuilds the HTML and compares it to the saved version. It needs Python Playwright and Chromium. Set CHROME_BIN to a working Chromium executable if the system command does not locate one. Viewing the HTML only needs a browser.
- The optional commands `bash replay.sh quick finite`, `bash replay.sh physics` and `bash replay.sh lean` reproduce the source-study suites. They require dependencies described in their original packages, including SymPy, NumPy, SciPy, CVXPY with solvers, a C++ compiler and the relevant TeX and Lean installations. These suites can take substantially longer. The original selection and exhibit checks can also be run using `bash inputs/NIGHTFALL_19/replay.sh --selection-lean --exhibit --browser`.
- The checks write under `work/` after restoration. The shipped evidence directory is read-only by convention. Rebuilding after editing source requires a working copy because the original manifest authenticates the shipped version. Retain the sealed original for comparison.

### Scope and credit

The new price curve is a computer-assisted proof offered for independent review. Its exact finite checks are reproducible. The arithmetic lemmas import finite incidence inequalities as hypotheses. No assertion of complete Lean verification, experimental quantum hardware validation, outside referee approval or global novelty is made. Earlier work is kept under its own dates and credits. OpenAI tools assisted in mathematical development, computation and writing. No work was submitted or published as part of this edition.

