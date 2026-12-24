# Real Conditions, Possibilities, and Probabilities — Lean package

Lean 4 development for *Real Conditions, Possibilities, and Probabilities: A Classical–Quantum Theory of
Structure and Statistics* (Devin J. Wright, NIGHTFALL). The manuscript is not part of this folder.

- `NIGHTFALL_rcpp_lean_2026-12-23_v8.zip`: source package (Lean 4.36.0, Mathlib `fc4f59e5`, pinned in
  `lake-manifest.json`). It contains, unchanged, the Lean developments of *The Calculus of Structure* (with Part III of its
  second edition) and of *The Geometry of Statistics*, and the new files under `Nightfall/RCPP/`.
- `SHA256SUMS`: checksum of the ZIP.
- `README_RCPP.md`: crosswalk from manuscript results to Lean declarations (copy of the file inside the ZIP).

Replay: unzip, then in `NIGHTFALL_flagship_unification_lean/` run `lake exe cache get` (or build Mathlib),
then `bash verify_all.sh`. Expected, each on `propext`, `Classical.choice` and `Quot.sound` only: 300 declarations
(Calculus), 253 (unification files), 106 (Calculus Part III), 283 (Geometry of Statistics, 31 negative controls
rejected) and 88 (Real Conditions, 21 negative controls rejected); final line `ALL CHECKS PASSED (...)`.

Licence: CC BY-NC-SA 4.0 (see `LICENSE` inside the ZIP).

Devin J. Wright conceived and directed the research, coordinated the AI systems used, and reviewed all of the
work. Claude and ChatGPT assisted with the mathematics, the Lean proofs, drafting and verification scripts.
- `superseded/`: the earlier v6 (73 declarations) and v7 (84 declarations) packages, kept unchanged.
