# Lean replay package for "A Structural Theory of Recoverability"

`NIGHTFALL_recoverability_lean_frozen_20261222.zip` is the Lean 4 replay
package for the 22 December 2026 edition of *A Structural Theory of
Recoverability* (NIGHTFALL). `COVERAGE.md` gives the status of every numbered
result of that edition (43-page numbering), revised 23 December 2026.

## Theorem 8.3

Theorem 8.3 (width and adaptive obstruction) is proved in full in this
package's bundled Lean, in the modules `Nightfall/AffineWidth.lean`,
`Nightfall/Support.lean`, `Nightfall/LocalBound.lean`,
`Nightfall/RingResolution.lean`, `Nightfall/WidthBound.lean`,
`Nightfall/Adaptive.lean` and `Nightfall/Descent.lean`
(`affine_arrangement_width_iff`, `Support.affine_cd`, `Support.polynomial_cd`,
`affine_adaptive_bound`, `polynomial_adaptive_bound`).

## Replay

Pinned: Lean `leanprover/lean4:v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

    sha256sum -c SHA256SUMS
    unzip NIGHTFALL_recoverability_lean_frozen_20261222.zip
    cd recoverability-lean/lean
    lake exe cache get && bash audit_ci.sh

`audit_ci.sh` builds the package, scans for `sorry`, `admit` and `axiom`,
checks `#print axioms` for all 321 audited names (only `propext`,
`Classical.choice` and `Quot.sound`), and runs the negative controls.
Without the Mathlib cache, skip `lake exe cache get`; `lake build` then
compiles Mathlib from source.

## Credit

Devin J. Wright conceived and directed the research, coordinated the AI
systems used, and reviewed all of the work. Claude and ChatGPT assisted with
the mathematics, drafting and verification scripts.
