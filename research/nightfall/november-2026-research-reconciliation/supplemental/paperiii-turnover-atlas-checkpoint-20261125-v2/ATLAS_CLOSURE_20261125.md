# Paper III — local atlas closure, 2026-11-25

## Verified new results

- `ProductBUTurnoverChart.lean`: complementary coordinate from rank-nullity, ambient smooth inverse chart, including interior points where the time derivative vanishes.
- `ProductBUPhysicalAtlas.lean`: actual closed-time zero-fiber subtype, interior and entrance charts, smooth transitions, charted space, smooth one-manifold structure, and exact identification of its boundary with the time-zero fiber. Main theorem `Nightfall.ProductBUPhysicalAtlas.physical_regular_manifold` assumes smoothness, codimension one, derivative surjectivity at actual zeros, entrance transversality, and absence of exit zeros; it does not assume a manifold, atlas, boundary identity, or nonvanishing time derivative at interior points.

Both modules compiled locally and passed fresh `leanchecker -v` replays (exit 0); see receipts. Audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Linter warnings do not affect kernel validity. No non-author review is asserted.

## Exact scope

This discharges the general manifold construction and boundary identification of PR #1147 section 5, including turnover points. The theorem remains conditional on its explicitly stated analytic hypotheses. Connecting these hypotheses to the concrete homotopy, the parametric Sard step, external one-manifold classification, and the final sphere-zero contradiction has not been certified in this checkpoint. The full Paper III manuscript is not certified. Prior `STATUS.md` records the previous checkpoint, not the new atlas status. No repository mutations or GitHub compilation workflows were initiated.

## Replay

Pinned Lean 4.36.0-rc2, Mathlib commit `9d581dfff2e41de989072ea63abf3daf69311520`; runtime custody in `runtime/manifest.json`. Restore the original runtime as in the previous checkpoint and set `NIGHTFALL_RUNTIME` to its path. From this directory:

```sh
sha256sum -c SHA256SUMS_v2
R=${NIGHTFALL_RUNTIME:-/mnt/data/lean-workbench/runtime}
export NIGHTFALL_RUNTIME="$R"
export PATH="$R/lean/bin:$PATH"
export LEAN_PATH="$PWD/build:$R/mathlib-lib:$(printf '%s:' "$R"/packages/*)"
./lean-run -o build/ProductBUTurnoverChart.olean src/ProductBUTurnoverChart.lean
./lean-run -o build/ProductBUPhysicalAtlas.olean src/ProductBUPhysicalAtlas.lean
leanchecker -v ProductBUTurnoverChart
leanchecker -v ProductBUPhysicalAtlas
```
