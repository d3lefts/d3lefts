# NIGHTFALL frozen theorem replay

The main declaration is `Nightfall.Flagship.frozen_flagship` in `e2e/FrozenFlagship.lean`.
This package contains the 45 Lean modules in replay order, the replay driver, and the CI workflow.

Pins:

- NIGHTFALL source commit: `40045c3e6acd1e98e42f5d22d1fd866ee3ee4382`.
- Lean: `leanprover/lean4:v4.36.0`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- External arithmetic source: `lsernau/abc-lean` at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`.

From a shell using the pinned Lean toolchain, check out the exact external source commit and obtain its pinned Lake dependencies. In that checkout run:

```sh
lake exe cache get Mathlib
lake build New.Corollaries.PowerSum.LowerBound New.WittVanishing.Range Lib.Height.Combination
```

Then from this archive run:

```sh
./e2e/replay_e2e.sh /absolute/path/to/abc-lean
```

The replay recompiles the NIGHTFALL modules from Lean source in an empty temporary build directory. It uses the pinned upstream arithmetic dependencies, checks the final declaration's transitive axioms, and requires a false constant-equation claim to be rejected. This is a formal verification receipt, not an external mathematical review or a publication.

Verified successful CI: https://github.com/d3lefts/d3lefts/actions/runs/50566997026/job/156030041283
The attached log is the replay step from that exact job. The combined theorem depends only on propext, Classical.choice, and Quot.sound. The intentionally false statement failed with unsolved goals. The proof is on the verification branch; it was not merged to main or submitted for publication.
