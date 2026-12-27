# NIGHTFALL Q2 manuscript — reproducibility note

Title: Quadratic Influence Without a Bias Floor: A Universal Variance–Influence Inequality on Finite Product Spaces
Author: Devin J. Wright (NIGHTFALL Research Program); AI-assisted research and Lean formalization.
Draft version: 1.0, November 14, 2026. Not peer reviewed.

## Paper files

- `NIGHTFALL_Quadratic_Influence_2026.pdf`: typeset research manuscript (17 pages).
- `NIGHTFALL_Quadratic_Influence_2026.tex`: complete editable LaTeX source.

## Build

Install a standard TeX Live distribution with `amsmath`, `amsthm`, `booktabs`, `microtype`, `hyperref`, `xurl`, `fancyhdr`, `lmodern`, and `lastpage`. From the source directory:

```
pdflatex -interaction=nonstopmode -halt-on-error NIGHTFALL_Quadratic_Influence_2026.tex
pdflatex -interaction=nonstopmode -halt-on-error NIGHTFALL_Quadratic_Influence_2026.tex
```

## Mathematical proof anchor

- Repo: https://github.com/d3lefts/d3lefts
- Merged source theorem PR #525: https://github.com/d3lefts/d3lefts/pull/525
- Pinned proof commit: `a558a4dd7a2f2c7db521658c6d59d204758eb934`
- CI: https://github.com/d3lefts/d3lefts/actions/runs/43644790107
- Formal declaration: `Nightfall.Observability.ActualSourceQ2364Terminal.actual_source_q2_364_unconditional`
- File: `research/nightfall/formalization/observability/ActualSourceQ2364Terminal.lean`
- Q2 constant: `K^2 = 364.552683277395...`

## Claim boundaries

The unconditional core is a finite common-alphabet product law, finite coordinate set, bounded pointwise Efron–Stein degree <= 2, and heat-bath conditional variance influence. Heterogeneous alphabets have a conventional embedding/retraction corollary described separately in the manuscript; they are not a separate named Lean terminal. The coefficient 100.946... is source-certified only in the zero-singleton subclass, and coefficients below 100 are conditional. The paper does not claim external peer review or uncontested global priority.

## Artifact hashes

See SHA-256 sums included in the accompanying final answer or rerun `sha256sum` locally.
