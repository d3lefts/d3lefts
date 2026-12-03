# GE v6 §11: Walsh-table handoff

## Shared work and boundaries

- §8 is already integrated on the live certification branch at [7345fb4](https://github.com/d3lefts/d3lefts/commit/7345fb43b66f0042a14f56510babed6659d7b0a3). Do not cherry-pick the duplicate integration branch. The [standalone fresh receipt](https://github.com/d3lefts/d3lefts/actions/runs/47039470909) covers the 12 local-move/coset and component-entropy declarations, not all of §8.
- This change leaves the live certification branch, compiler lock, manuscript statements, selector, replay inventory, and `GEMain` untouched. The new Lean file is an **uncompiled candidate**, deliberately not counted as coverage or part of a receipt.

## Exact independent replay

Run `node research/nightfall/generation-extraction-v6/check_orbit_walsh.mjs` from the repository root (Node builtins only). The replay decodes the packed orbit witness, verifies every orbit size and every generator/transpose label identity, checks all 2,816 basis-pair transpose identities, and runs an exact integer Walsh transform for each column. It matches all 327,680 mask-column pairs in `GEOrbitTable`. There is no numerical solver. The dual rational specs in the checker were recovered by exact inversion of the integer table; this verifies their realization, not their agreement with the frozen PDF. Compare those two specs with the manuscript before using them to close its dual statements.

## Lean path

1. `project/GEOrbitWalshReduction.lean` gives the finite sum change of variables and reuses `orbit_parent_transport` for reduction to the 30 representatives. It defines the explicit transpose permutations and attempts the orbit-invariance bridge using `orbit_index_invariant`.
2. Prove the concrete signed bit-dot transpose identity. Each swap is self-transpose; the transpose of each shear is its conjugate by the all-factor basis swap. One path is bilinearity over XOR plus the small finite basis check; avoid evaluating a universal claim on all mask pairs. With this identity the reduction no longer needs any hypotheses on the numerical Walsh table.
3. At representatives, certify the actual scaled integer sum. Split it into bounded chunks or prove the fast transform by the two-half recurrence, rather than reducing a single large expression. Endpoints should relate the actual sum over `BitVec 16` to the stored row, not only assert consistency of a second literal table.
4. Connect the signed mask sums to `GEWalshCollision.walshReal` via the bit-dot characters and the stated scales, prove the character map is exhaustive, and route the checked inequalities into the existing analytic collision theorem. Verify statement alignment before adding endpoint names to the receipt.

Do not remove the bit-dot, representative, or character equivalence gates merely to make diagnostics pass. Physical-query bridges are independent and untouched.
