# The Limits of Determination
Devin J. Wright · NIGHTFALL Research · 26 December 2026

A theorem-level synthesis of *Determination Under Evolution*, collected edition 19.1 (417 pp.; SHA-256 `0c330419501744bed6afc24aeed38c32002d9018e69242ac3093056a4562e98e`). The reference manuscript is `NIGHTFALL_The_Limits_of_Determination.pdf`, 9 pages.

## Reproduction
The three included checkers use Python's standard library and have no external data requirements:

```sh
python3 check_nine.py
python3 check_structure.py
python3 check_clock_pairs.py
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The first two scripts were written against the collected edition independently of the author's archived checker. The clock checker is the earlier NIGHTFALL independent AI derivation replayed on December 26. The `v18_independent_shear_modes.log` file is the earlier independent algebraic check of variable-coefficient actions, mode signs and frame weights; it is not a new replay. These tests supplement the written arguments. Mod-prime full rank implies full rank over the rationals for the tested integer matrices; the proof covers arbitrary real lines. The exact nine-site distance checks are finite rational evaluations; the general formulas have the analytic matching argument in the paper. No fresh end-to-end Lean certification is asserted.

The manuscript provides claim-level priority comparisons with primary sources. Independent AI proof reading and computation are not independent human peer review or exhaustive worldwide priority clearance. The synthesis is prepared for the author's review; Zenodo publication is a separate action.
