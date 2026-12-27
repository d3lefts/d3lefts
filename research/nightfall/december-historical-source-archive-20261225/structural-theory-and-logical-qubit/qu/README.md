# (Now You See Me) Now You Don’t

**Local determination and recovery of a logical qubit**  
Devin J. Wright · Revision 2 · 21 December 2026 · Private working manuscript

Start with `Now_You_See_Me_Revised.pdf`. The LaTeX source is `Now_You_See_Me_Revised.tex`. The bibliography is embedded. The two figure PDFs ship with the source. The original eight-page manuscript and its source are unchanged.

## Reading the revision

The main theorem compares K, the smallest order of all marginals that determines one target among arbitrary density matrices, with Q, the smallest size of one region that perfectly recovers an unknown encoded qubit. The physical label is fixed throughout each comparison. The two costs can occur in either order.

| Section | Contribution in this draft |
| --- | --- |
| 1–2 | The full set of attainable pairs, including both off-diagonal pairs for the isolated 18-site support. Figure 1 gives three examples. |
| 3–5 | One observable quantity controls best entanglement fidelity and distinguishability on the compatible disc. Two column parameters locate the generic thresholds. |
| 6 | A quantitative upper bound on the global trace distance for arbitrary competitors given approximate marginal data and the internal determination hypothesis. No sharpness claim is made for the exponents. |
| 7–9 | Local tables, the parity argument for coupled stabilizers, product phases and the distinction between exact and approximate decoding. |
| 10 | An explicit non-product visibility curve and its exact comparison with all product phases. Figure 2 plots the boundary. Log-concavity concerns visibility, which equals twice the optimal fidelity minus one. |
| 11–12 | Four witnesses on 18 sites and the exact concurrence and distance to biseparable states for mixed logical states under a cut rank condition. |
| 13–14 | Exact local costs for strict concealment, the finite computations, the intersecting-code case, padding and the open question of joint gate costs. |

The revised results are proposed mathematical arguments. The accompanying tests are finite computations. No independent human referee, formal verification or exhaustive priority clearance is claimed. The revision used AI assistance as described in the manuscript.

## Check the archive

From an extracted copy on a system with SHA-256 utilities and Python 3.11 or later, run

    sha256sum -c SHA256SUMS.txt
    python3 -B replay.py > replay-local.txt
    diff -u expected.txt replay-local.txt

The scripts use the Python standard library, no network and no external data. Run with assertions enabled. The wrapper stops at the first nonzero exit. The recorded output was produced in about 26 seconds with Python 3.12.16. The Python version line and representation of unordered objects may differ on other interpreters. Use the exit status and explicit checks to decide whether the calculations succeeded.

| Program under checks/ | What it tests |
| --- | --- |
| verify.py | Original verification with the increasing-mask correction. Imports the supplied seed.py and magic_price_certificate.py. |
| audit.py | Separate implementation of the local costs, exact phase sums, both gate enumerations, short connectedness certificates and symbolic parity for one, two and three blocks. |
| extra.py | All 2,228,222 nontrivial unordered local cuts, physical stabilizer ranks on 18 sites and the counterexample to the old ordering assumption. |
| regions.py | Physical partial traces, complementary erasure tests, isolated-block cosets, 2,340 rational ensemble checks, the coupled profile and all six pairs on each two-block example. |
| stability.py | Two explicit observables on a six-site code and 483 pure competitors at each of two orders. All comparisons use integers or rational numbers. |

The physical checks enumerate subsets that can have a nonzero reduced cross term. All others have visibility zero. For two blocks the code groups equivalent subsets by their sole cross shift and projection kernel, evaluates the resulting sparse sums and checks a literal partial trace for a representative of each distinct value. At the upper endpoint a full-rank set is a sufficient witness. A tuple (a,b,d) in the output represents (a + b sqrt(2))/d. The code preserves other radicals during intermediate comparisons.

## Rebuild the paper

Run both commands in the same directory as the TeX source. A standard TeX Live installation with Latin Modern, the AMS packages, booktabs, microtype, graphicx, xcolor, fancyhdr, titlesec, geometry and hyperref suffices.

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Now_You_See_Me_Revised.tex
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error Now_You_See_Me_Revised.tex

The tested engine was pdfTeX 1.40.26. Dates and PDF identifiers can change when rebuilding. The PDF figures are vector drawings. To regenerate them, run `python3 figures.py` with ReportLab installed, then build the manuscript twice. ReportLab 4.4.10 was used here. Figure regeneration is optional and separate from the mathematical checks.

## Provenance

`RESEARCH.md` records the tests, the main limitations, corrections and source fingerprints. `REFERENCES.md` maps the external sources to the claims that use them and distinguishes Wright’s earlier results. `SHA256SUMS.txt` covers every payload file except the manifest itself. Check integrity before rebuilding or editing files.
