# Real Conditions, Possibilities, and Probabilities — Lean package

Lean 4 development for *Real Conditions, Possibilities, and Probabilities: A Classical–Quantum Theory of
Structure and Statistics* (Devin J. Wright, NIGHTFALL). The manuscript is not part of this folder.

- `NIGHTFALL_rcpp_lean_2026-12-23_v7.zip`: source package (Lean 4.36.0, Mathlib `fc4f59e5`, pinned in
  `lake-manifest.json`). It contains the Lean development of *The Calculus of Structure* unchanged, and the new
  files under `Nightfall/RCPP/`.
- `SHA256SUMS`: checksum of the ZIP.
- `README_RCPP.md`: crosswalk from manuscript results to Lean declarations (copy of the file inside the ZIP).

Replay: unzip, then in `NIGHTFALL_flagship_unification_lean/` run `lake exe cache get` (or build Mathlib),
then `bash verify_rcpp.sh`. Expected: 84 declarations depending only on `propext`, `Classical.choice` and
`Quot.sound`; 19 perturbed statements (negative controls) rejected; final line `ALL RCPP CHECKS PASSED`.

Licence: CC BY-NC-SA 4.0 (see `LICENSE` inside the ZIP).

Devin J. Wright conceived and directed the research, coordinated the AI systems used, and reviewed all of the
work. Claude and ChatGPT assisted with the mathematics, the Lean proofs, drafting and verification scripts.
- `superseded/`: the earlier v6 package (73 declarations), kept unchanged.
