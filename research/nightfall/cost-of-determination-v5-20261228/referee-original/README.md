# The Cost of Determination · v5 referee audit

Devin J. Wright · NIGHTFALL Research · 27 December 2026

This is the evidence for an internal technical review. The reviewer participated in preparing v5. The submitted PDF, source ZIP and prior reports are separate inputs. The review changes none of them. PLAN.md records the initial tests. The exact maxima on page 5 of the report were a subsequent deduction, outside that initial plan.

## Replay the new calculations

Extract this archive and use the directory containing run.sh. The reference environment used Bash, GNU coreutils and diff, Python 3.12.16, SymPy 1.14.0 and g++ 14.2.0. The optional PDF comparison uses PyMuPDF 1.26.6.

    sha256sum --check --quiet SHA256SUMS
    bash run.sh

The runner builds in a temporary directory and checks every output against its saved log. To include the document comparison, supply in order the v5 source root after rebuilding, the separate distributed v5 PDF and the distributed v4 PDF.

    bash run.sh /path/to/v5 /path/to/saved-v5.pdf /path/to/saved-v4.pdf

## Evidence and limits

| Question | Method | File | Limit |
| --- | --- | --- | --- |
| Does the two-candidate bound lose a layer? | Compare all layers with the two endpoints, enumerate small antichains and count the 32-label examples directly | layers.py | Finite tests of a general argument |
| What are the two exact finite maxima? | Enumerate all membership-cell populations for each surviving proof size, test whether enough labels can be omitted, bound the numerator by inclusion-exclusion | overlaps.cpp | Upper bounds for these two demands, with the capacity reduction on report p. 5 |
| Can these bounds be attained? | Enumerate choices of p elements per initial row and count private misses and added complements | construction.py | Explicit extremizers for these two parameter pairs |
| When does coverage fail? | Count losses by symmetry orbits and optimize the normalized ratio in exact fractions | rank.py | Disjoint groups, at most ten labels in the test |
| Do the cutoff signs and shear powers agree? | Compare finite Hamiltonian matrix actions over the integers with the formulas | derivations.py | No inference about continuity or positivity in infinite dimensions |
| Was the same document reviewed? | Check both digests and all pages, destinations and registered statement locations | pages.py | Link objects are compared without contacting external URLs |

The analytic counterexample on p. 3 has a direct check. The inverse Laplacian removes constants on a closed connected slice. At the scalar data in the proof of Theorem 36.3 a constant advance changes the scalar with nonzero first derivative while the proposed time coordinate stays zero. The local argument in Corollary 42.2 uses a different generator. Test a corrected statement on the mean-zero subgroup and independently on a nonzero constant advance.

## Submitted verification suite

From a clean v5 source root use the dependencies in the submitted README, including NumPy 2.3.5, Node.js 24.24.0 and pdfTeX 1.40.26. Use the separate v4 source root for the baseline comparison.

    sha256sum --check --quiet SHA256SUMS
    python3 compare.py /path/to/v4/paper
    bash build.sh
    sha256sum --check BUILT_PDF.sha256
    ABC_LEAN_SOURCE=/path/to/abc-lean CHECK_UB=1 bash verify.sh

The baseline comparison output is baseline.log. The last command produced replay.log. The optional source check used the two required files from [lsernau/abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). It compares source blobs and declaration text. No upstream Lean build was run. Omitting ABC_LEAN_SOURCE skips that check.

The specific prior reports were the supplied v3 assessment, NIGHTFALL_v4_Referee_Report.pdf and the [independent report pinned at 33d354f](https://github.com/d3lefts/d3lefts/blob/33d354f4c2070335c2dc3fd9664bf196a52b026f/research/nightfall/cost-of-determination-v4-20261227/INDEPENDENT_REFEREE_REPORT.md). For the product bounds the author's available Wyner v0.7 supplied Lemmas 3.1 and 3.2. The cited Zenodo record was unavailable during this check. The review does not establish priority.

## Reference files

INPUTS.sha256 identifies the five saved inputs by their original names. The two PDF encodings of v5 are identified in pages.log. The reference version of the report is built in a writable directory with two passes of the command below. The saved PDF can carry additional provenance metadata.

    pdflatex -interaction=nonstopmode -halt-on-error report.tex

The reference report SHA-256 is cf37dc00f63893b297d6a18508184095e0c4c52203cab8f326e8f79208391ba6.
