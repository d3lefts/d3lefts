# A Structural Theory of Optimization and Certification

Devin J. Wright · NIGHTFALL · Circulation draft v0.4 · 21 December 2026

This archive contains a single 43-page research manuscript in PDF and standalone LaTeX. The overlap classification, explicit separations, continuous theory and arithmetic realization use one set of definitions and one bibliography. Previous releases remain unchanged.

## Reading paths

| Pages | Subject |
|---|---|
| 1–4 | Recovery, the pricing convention and the exact cost of labelling affirmative leaves |
| 5–12 | Lower bounds, tolerance, shared feasibility, order statistics and Ferrers overlap |
| 13–18 | Connectivity, coefficient fields, the six-vertex example, the full multigraded formula and scan saturation |
| 19–23 | When the gap grows, equality at width, unit quotas through dimension two and the fixed 52-block example |
| 24–27 | Transport, verifier acceptance and finite obstructions for arbitrary profile sets |
| 28–33 | Simultaneous curvature bounds, active coefficients, separation and dimensional transfer |
| 34–36 | Finite windows, integer widths, rational intervals and refinement |
| 37–43 | Checks, context, limits, arithmetic realization and bibliography |

Section 6 uses a support complex whose facets are complements of inclusion-minimal alternatives. Its vertices correspond to blocks that can fail together. This differs in general from the independence complex used to characterize the universal scan. The notation is fixed on pages 16 and 18.

## Reproduce

From this directory, use Python 3.10 or later with assertions enabled. Only the Python standard library is required for the mathematical checks. The offline controls for the interactive Figure 1 use Node.js. Saved runs used Python 3.12.16 and Node.js 24.24.0.

    sha256sum --check SHA256SUMS
    python3 -I checks/run_all.py
    node checks/check_figure.cjs

The expected outputs are in notes/replay.txt and notes/figure-replay.txt. The manifest covers every other file, including historical records. Historical manifests refer to inputs from earlier versions. They are preserved for provenance. The 13 Python programs include independent computational routes within the same project. They do not constitute outside peer review. The scan sample includes fixed-seed tests. The finite minimax programs search coordinate trees. The proofs supply the bounds against arbitrary affine tests. Only the expressly stated conclusions extend to polynomial tests.

Open figures/thresholds.html for the interactive disjoint-block example. For the two counterexamples use certificates/facets.txt and certificates/triangles52.txt. These files list facets. Complement each facet in its full vertex set to obtain the actual alternatives. The file certificates/complex52.json also supplies oriented permutation labels. The exact tree in certificates/tree8.json can be replayed by checks/check_small.py.

## Build

A standard full TeX Live installation with pdfLaTeX suffices. The figures and references are embedded. Run from the manuscript directory and repeat until cross-references settle.

    cd manuscript
    pdflatex -halt-on-error NIGHTFALL_Optimization_Certification_v0.4.tex
    pdflatex -halt-on-error NIGHTFALL_Optimization_Certification_v0.4.tex
    pdflatex -halt-on-error NIGHTFALL_Optimization_Certification_v0.4.tex

The archived PDF was built with pdfTeX 1.40.26. Metadata can vary between builds.

## Status

The proof changes and unresolved questions are indexed in notes/revision.md. The evidence plan and outcomes are in notes/research_log.md. The historical documents in notes/history describe their respective versions only. For this revision the manuscript and current notes take precedence.

This is an AI-assisted draft for review. It has no independent specialist sign-off, formal theorem verification or comprehensive priority determination. The conditional forward arithmetic result and the two cited numerical transfers retain their external dependencies. No public submission is part of this revision.
