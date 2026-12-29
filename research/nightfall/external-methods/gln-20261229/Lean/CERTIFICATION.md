# End-to-end GLN asymmetric transfer certification

December 29, 2026, 18:46:06 UTC: all seven proof modules compiled and separate `leanchecker` replays returned exit 0. Lean v4.34.0, official commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b; Mathlib 5ed2965256430c3649e86755f9576b54eca72435. All new module declarations were checked against the pinned imported environment. No source declaration uses `sorry`, `admit`, `axiom`, or `native_decide`. Endpoint `#print axioms` checks show only `[propext, Classical.choice, Quot.sound]`.

## Exact result

`Nightfall.GLN.near_kronecker_asymmetric` is the matrix theorem, with the same definitions, quantifiers, dimension and dictionary size bounds, input height m and output m as GLN's `near_kronecker`; the two input annihilator heights change from m^70 and m^70 to **m^4 and m^10**. `Nightfall.GLN.near_kronecker_10` is the symmetric corollary, with existential witness C=10. `Nightfall.GLN.tensor_asymmetric_field` removes the first dictionary's cardinality bound altogether, with the same remaining hypotheses. This is a quantitative strengthening, not an optimal-exponent classification. The underlying GLN definitions and the Fourier-averaging construction are attributed to pinned GLN source; adapted portions use the Apache-2.0 license.

## Proof route

The full certificate uses the real Bohr approximation lemma with sharper Gaussian decay and a central-binomial lower bound, an exact m^10 Fourier condition at half-radius, and centering of integral **successive differences** in a discrete rounding chain. It invokes the Archimedean limit to obtain the real transfer, extends to arbitrary characteristic-zero fields by finite rational basis expansions, and reindexes to the original matrix Kronecker product. In contrast to the written projected-lattice connected-cover argument, this version avoids a compact quotient lemma. No analytic approximation or rounding step appears as an extra assumption of the final theorem.

## Receipts

- `KernelCore.log`: independent kernel replay of SharpBohr, SharpCos, AsymmetricParameters, AsymmetricChain, AsymmetricContraction: exit 0.
- `KernelFullTransfer.log`: independent kernel replay exit 0, 18:45:28 UTC.
- `KernelMatrixAdapter.log`: independent kernel replay exit 0, 18:46:06 UTC.
- `ContractionBuild.log`, `Chain.log`, `Parameters.log`, `SharpCos.log`, `SharpBohr.log`, `FullTransfer.log`, `GLNMatrixAdapter.log`: actual build/axiom outputs.
- `SHA256SUMS.txt` records exact source and kernel receipts. `replay.sh`, dependency manifests, `SOURCE_PINS.json`, `lean-toolchain` and `REPLAY.md` document reproduction.

The kernel replay verifies each new module against its imported environment, not a separate fresh rebuild of every Mathlib declaration. This certifies the complete strengthened GLN tensor theorem and matrix adapter, not all GLN mathematics, every separate NIGHTFALL projected-lattice construction, or physical unified theory closure. It is not external human review or a new global priority assessment.
