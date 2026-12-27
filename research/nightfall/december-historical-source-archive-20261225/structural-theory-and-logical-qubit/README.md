# A Structural Theory of Observation, Optimization and Certification

**Devin J. Wright · NIGHTFALL · 21 December 2026**  
Integration 1 · private research manuscript and reproducibility supplement

Start with **Structural_Theory.pdf**, the integrated 87-page manuscript. Page 2 is a linked guide. Theorems A–C on pages 3–6 explain why the three subjects occur in one paper. Pages 71–77 give the fixed-signal construction, the full two-block region and the stability results. The archived manuscripts have their own numbering.

## Verify and run

From the directory containing this README, on a system with Python 3.11 or later, SymPy 1.14.0, Node.js and a SHA-256 utility, run

```sh
sha256sum -c SHA256SUMS.txt
python3 -B replay.py
```

Test environment used here was CPython 3.12.16, SymPy 1.14.0 and Node.js 24.24.0 on Linux. No network or Lean installation is needed for this replay. Enable assertions and unset PYTHONOPTIMIZE. The driver verifies the manifest and all nested manifests. It runs separate processes for the checks, compares their output with archived text, regenerates the arithmetic witness CSV in a temporary directory and stops on disagreement. It ignores line-ending differences and the recorded interpreter version in the optimization transcript. The final line on success is

```text
PASS 14 replay groups. Lean is outside this finite replay.
```

The standard-library subset and the two independent directions of the local resource calculation can also be run separately.

```sh
python3 -B replay.py --quantum
python3 -I tests/upper.py
python3 -I tests/lower.py
```

The first command runs eight groups, including the original quantum and referee checks. The last two programs do not import each other or either original gate enumeration. Their expected outputs are in expected/upper.txt and expected/lower.txt. The complete run also includes both historical search implementations. The extra checks in tests/ read the actual printed local certificates where indicated.

## Rebuild the manuscript

In a working copy with a full TeX Live installation including Latin Modern, TikZ, titlesec, enumitem and microtype, run

```sh
cd src
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Structural_Theory.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Structural_Theory.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Structural_Theory.tex
```

The tested engine was pdfTeX 1.40.26. The bibliography is in references.tex. The two quantum vector figures are included. To regenerate them optionally run `python3 figures.py` in src with ReportLab 4.4.10. The other diagrams are drawn by TeX. Timestamps, PDF IDs and font versions may change regenerated PDF bytes. The supplied digest covers the exact distributed PDF. Verify the archive before regenerating any included file.

## How to inspect the evidence

| Location | Contents |
|---|---|
| src | Complete integrated source and vector figures |
| tests and expected | New checks, the earlier exact-pattern audit and comparison logs |
| opt | Original optimization v0.4, 13 Python programs, Node figure test, certificates and notes |
| ar | Original arithmetic manuscript, independent finite controls and exact partition CSV |
| ar/certification | Archived 45-module Lean project, toolchain and dependency pins, workflow and earlier replay log |
| qu | Original 15-page quantum revision, its five checks and primary-source notes |
| review | Eight-page AI-assisted referee report, source, three programs and expected logs |
| REVIEW.md | Disposition of the referee requests and a result-by-result correspondence |
| RESEARCH.md | Research design, input digests, proof dependencies, controls and open questions |

The nested packages are frozen records. Run their standalone instructions from the appropriate subdirectory. Their page references, proof status and older bounds belong to the corresponding earlier drafts.

## Verification boundary

The archived Lean declaration concerns the arithmetic result identified in Section 20. Its replay requires the pinned external arithmetic project and dependencies. Follow ar/certification/README.md, using `bash e2e/replay_e2e.sh /absolute/path/to/abc-lean` from ar/certification after building the dependencies. The original workflow and log are included. This integration did not run the external Lean build. The checks here verify finite identities, constructions and controls. They do not constitute a formal proof of the new arguments or a human referee decision.

This is a private snapshot. Permanent deposit, a DOI, priority clearance and independent specialist review remain outstanding. No file has been submitted to a journal or published by this revision.
