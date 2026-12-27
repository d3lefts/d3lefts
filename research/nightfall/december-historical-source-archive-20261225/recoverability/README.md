# A Structural Theory of Recoverability — final manuscript source

Devin J. Wright, NIGHTFALL Research

## Build

Use a standard TeX Live distribution with amsart, geometry, TikZ, graphics, booktabs, tabularx, enumitem, mathtools and hyperref. In the root of this archive:

    pdflatex -interaction=nonstopmode -halt-on-error Recoverability.tex
    pdflatex -interaction=nonstopmode -halt-on-error Recoverability.tex
    pdflatex -interaction=nonstopmode -halt-on-error Recoverability.tex

The resulting Recoverability.pdf is the manuscript. The separately delivered PDF was compiled from these modules.

## Mathematical source and verification

The complete earlier v6 LaTeX and evidence package was recovered; v7 was available as a PDF rather than editable source. The final source reconstructs the v7 AMS-style layout and section ordering from the earlier modular source, with the additional hypersurface results and explicit conditional boundaries. It is not a byte-identical reproduction of v7 prose. The deepest-deficit theorem follows v7; the intermediate-deficit ideal containment and equality under disjoint interpolation were added in this revision. Its exact four-node parabola case can be checked independently by:

    python3 checks/intermediate_deficit.py

The checker requires SymPy. It uses exact rational Groebner computations and tests the explicit product certificate in all four cylinder ideals.

The byte-for-byte earlier archive is included at replay/Recoverability_v6_Source.zip. Extract it into an empty directory and use its own instructions:

    python3 verify.py

The earlier package contains its own checksums, historical manuscript, verification ledger, Lean source, and CI receipts. Those receipts describe the earlier audited statements and are not a fresh Lean replay of this final edition. The arithmetic high-power conclusions remain conditional on (PS); the displayed cutoff uses quantitative (PS). No claim of independent human review is made. The separate v7 replay archive described in the v7 PDF was unavailable for this rebuild.

Verify this final source package with:

    sha256sum -c SHA256SUMS.txt

The written proofs establish general statements; the finite calculations check particular examples only.

## Final editorial freeze

The related-work section and decoder attribution were restored and expanded from the dated priority audit (included as PRIORITY_AUDIT.md, which refers to the preceding manuscript hash). The audit is provisional and its source-access limitations remain. The historical Lean ledger is explicitly distinguished from current verification. No theorem statement or proof was intentionally changed in this editorial pass. The exact intermediate-deficit checker passed again; the legacy replay was attempted but exceeded the execution budget, so its earlier passing receipt is not a fresh complete replay. Three LaTeX passes completed without unresolved references or overfull boxes.
