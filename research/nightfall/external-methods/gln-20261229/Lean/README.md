# NIGHTFALL / GLN quantitative tensor proof

Source adaptation from `constantterm/gln` pinned at `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0; original license is included as `LICENSE-GLN-APACHE-2.0`. `SharpBohr.lean` adapts the harmonic averaging theorem of `GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/BohrTransference.lean` with the new Gaussian cosine inequality and improved central-binomial lower bound. All new proof modules were checked using Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, Mathlib revision `5ed2965256430c3649e86755f9576b54eca72435`. See the exact dependency manifest. This is a stand-alone proof; it does not require the huge GLN source tree.

- `AsymmetricContraction.lean`: integer annihilator and bounded contraction.
- `AsymmetricChain.lean`: reversible centering, small-step discrete rounding chain, bounded-error Archimedean limit. The chain uses differences of successive approximate lattice lifts, which are genuinely near the span. It is an alternative to the written projected-box/connected-cover argument, avoiding a compact quotient formalization.
- `AsymmetricParameters.lean`: squared central-binomial lower bound and exact parameter inequalities, including the factor-two-plus-margin rounding regime.
- `SharpCos.lean`: Gaussian cosine bound and a rational elementary lower bound π > 3.12.
- `SharpBohr.lean`: full finite Fourier approximation, adapted from source with sharper constants.
- `FullTransfer.lean`: combine the modules, use rational coefficient basis to extend from real scalars to any characteristic-zero field, and recover the flattened tensor theorem.

To replay, select a Lean 4.34.0 toolchain and a Lake project whose Mathlib package matches the pinned revision and has the dependency cache available. Set `MATHLIB_PROJECT` to that absolute project directory, then run `./replay.sh`. All modules are rebuilt before checking via `leanchecker`; imports use the exact dependency manifest. `leanchecker` replays each new module against its imported environment; this is not a fresh recheck of every Mathlib declaration. See the accompanying build and kernel logs for observed status.

`GLNMatrixAdapter.lean` reproduces the exact source definitions `Bdd`, `pair`, and `Near` under new names and uses the source's equivalence of flattened indices to re-establish the actual `Matrix.Kronecker` statement. The asymmetric theorem takes heights m^4 and m^10; the symmetric corollary supplies existential witness C=10. This is a strengthening of GLN's `near_kronecker` theorem, whose original proof chose C=70. No assertion about the smallest possible exponent is made.

To create a fresh dependency environment, the included `lakefile.toml`, `lake-manifest.json`, and `lean-toolchain` lock the project. Retrieve the compatible Mathlib cache using the normal Lake cache tool or build the pinned dependencies from source, then `MATHLIB_PROJECT=$PWD ./replay.sh`. The checked replay used an existing exact-Mathlib cache rather than duplicating downloads. The `pinned-dependency-manifest.json` is the byte-preserved manifest from that environment.
