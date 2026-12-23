# Lean replay packages for "A Structural Theory of Recoverability"

Current package: `NIGHTFALL_recoverability_lean_20261223.zip` (23 December
2026). It extends the 22 December package,
`NIGHTFALL_recoverability_lean_frozen_20261222.zip`, which is kept here
unchanged. Both are for the 22 December 2026 edition of *A Structural Theory
of Recoverability* (NIGHTFALL), 43-page numbering. `COVERAGE.md` gives the
status of every numbered result as of the 23 December package.

The 23 December package adds Lean for Lemma 4.1, Proposition 8.8, the last
clause of Theorem 9.4, Theorem 9.4's first equivalence, Corollary 9.6 and the
last two clauses of Theorem 9.8, and rebuilds the two EFSC theorems behind
Lemma 9.5 (from d3lefts commit `b74ed293`). The only hypothesis added is
`HighPowerRigidity`, the part of Theorem 9.4 that uses (PS); it is a
definition passed as an explicit argument. See the `README.md` inside the ZIP.

## Theorem 8.3

Theorem 8.3 (width and adaptive obstruction) is proved in full in the bundled
Lean of both packages, in the modules `Nightfall/AffineWidth.lean`,
`Nightfall/Support.lean`, `Nightfall/LocalBound.lean`,
`Nightfall/RingResolution.lean`, `Nightfall/WidthBound.lean`,
`Nightfall/Adaptive.lean` and `Nightfall/Descent.lean`
(`affine_arrangement_width_iff`, `Support.affine_cd`, `Support.polynomial_cd`,
`affine_adaptive_bound`, `polynomial_adaptive_bound`).

## Replay

Pinned: Lean `leanprover/lean4:v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

    sha256sum -c SHA256SUMS
    unzip NIGHTFALL_recoverability_lean_20261223.zip
    cd recoverability-lean-20261223/lean
    lake exe cache get && bash audit_ci.sh

`audit_ci.sh` builds the package, scans for `sorry`, `admit` and `axiom`,
checks `#print axioms` for all 337 audited names (only `propext`,
`Classical.choice` and `Quot.sound`), runs the negative controls and rebuilds
the two EFSC theorems. For the 22 December package the same command runs from
`recoverability-lean/lean` and audits 321 names.
Without the Mathlib cache, skip `lake exe cache get`; `lake build` then
compiles Mathlib from source.

## Credit

Devin J. Wright conceived and directed the research, coordinated the AI
systems used, and reviewed all of the work. Claude and ChatGPT assisted with
the mathematics, drafting and verification scripts.
