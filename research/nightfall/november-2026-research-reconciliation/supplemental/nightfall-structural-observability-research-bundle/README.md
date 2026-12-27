# NIGHTFALL dependent observability - 2026-11-13

This research bundle contains a six-page proof-bearing note, three executable exact-rational falsifiers, their machine-readable output, a critical reconstruction brief, and a dissertation integration note.

## Reproduce

```bash
python3 check_dependent_observability_exact.py
python3 check_separator_star_exact.py
python3 check_weak_gibbs_exact.py
pdflatex -interaction=nonstopmode -halt-on-error Dependent_Observability_Separator_Theorem.tex
pdflatex -interaction=nonstopmode -halt-on-error Dependent_Observability_Separator_Theorem.tex
```

Expected exact assertions: 869, 17415, 1314. Audits are finite falsifiers only. The mathematical transfer is conditional on finite-product Q2, an author-analytic theorem in the repository. External specialist proof review and exact-scope historical priority assessment have not occurred.

The page-level dependent-measure theorem is a standard block-representation consequence of product Q2 and classical cutset conditioning. The open, materially harder case is interacting components with a nonzero cross-component dependence structure and no cheap exact separator.
