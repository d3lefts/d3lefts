# Lean coverage of Theorem DS

Checked by: the pinned certification workflow, run
[51397082082](https://github.com/d3lefts/d3lefts/actions/runs/51397082082), commit
`c0f9b6584a88b1815acb3ee26c6eb0e578356a3b` (Lean 4.36.0-rc2, Mathlib `9d581dff`). Fresh kernel replay and named axiom
audit passed: only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`.
No outside human has reviewed the statements or the proof. This is not a novelty claim;
the priority check for Theorem DS is still open.

All names are in `Nightfall.DistanceSaturation`. Propositions are in
`project/DSStatements.lean`, whose hash is locked in `REPLAY_UNIT.json`.

| Part of `THEOREM.md` | Endpoint | Proposition |
|---|---|---|
| DS(a): K(ψ_ζ) ≥ d, every nonzero code and phase | `dsA` | `claimDSa` |
| DS(b): K_Cl = K_s = max(h_D, d) for saturated codes | `dsB` | `claimDSb` |
| DS(c): tensor closure, distance, dual order | `dsC` | `claimDSc` |
| DS(c), "Hence" sentence, two factors | `tensorOrder` | `claimTensorOrder` |
| Product distance, any two nonzero codes | `tensorDistance` | `claimTensorDistance` |
| Minimum words of a product code are the products of minimum words | `tensorMinWords` | `claimTensorMinWords` |
| h_D of a product code, any two codes | `tensorDualOrder` | `claimTensorDualOrder` |
| K(ψ_1) ≥ max(h_D, d), every nonzero code | `uniformLower` | `claimUniformLower` |

## Points for a reader

* **DS(b) no longer depends on the Branch paper.** The written proof cites its Clifford,
  Sandwich and covering-radius results. The Lean proof is direct. Upper bound: low-weight
  dual words confine a competitor to the code; its entries along each minimum word are
  visible; kernel vectors of a positive matrix propagate them over the span. Lower bound:
  below h_D the uniform memory has the same marginals as a translate of itself.
* **States.** `Op`, `marginal`, `density` and `UDA` come from the Geometry Before Coherence
  model. `GBCFiniteCore.lean` and `GBCModel.lean` are unchanged copies, because a replay
  unit is one project directory. DS(a) reuses `marginal_eq_below_distance`, which is a
  conditional lemma about marginals and not DS(a) itself.
* **Tensor codes** are defined as the span of the product words, inside words on `ι × κ`.
* **d versus P_\*.** These results are about the minimum distance d. The identification
  of d with the edit threshold is umbrella F1, proved separately in the
  FLAGSHIP_UNIFICATION v2 Lean package: for r-fold product ideals over any field, and
  for J_r over infinite fields only. It does not hold for J_r over F₂.

## Not covered

* The L-fold form of the "Hence" sentence, as one statement. It follows by iterating `dsC`.
* The code table in "Consequences": saturation of [3,2,2], repetition and simplex codes,
  and the strict-gap rows. So the GBC order 2^L (L ≥ 2) is not yet derived in Lean.
* Whether distance saturation is necessary for the formula. This is open.
