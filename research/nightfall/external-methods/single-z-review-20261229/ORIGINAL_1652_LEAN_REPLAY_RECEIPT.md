# Independent Uyar 41b Lean replay — 29 December 2026

Original source: Uyar, commit 85971c2db244a4109f904b40114bf547c58917c4; Zenodo DOI 10.5281/zenodo.24852133. Lean 4.34.0, commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b. Mathlib/dependencies at the pinned manifest, imported dependency cache; original author modules rebuilt incrementally locally.

`lake --no-cache build AmbidextrousSofa.Verify` completed successfully (3357 jobs); `lake --no-cache env leanchecker AmbidextrousSofa.Verify` returned exit 0 (silent output) in chained process session56904, collected 17:49 UTC. Final build log timestamp 17:37:59 UTC. Final module replay rechecks declarations of Verify against its imported environment; it is not a separate fresh replay of all imported dependencies. All four prior resource-failed batches successfully rebuilt in the two-thread recovery. Full compiler verification completed for the endpoint and its author modules.

Endpoint: `AmbidextrousSofa.C41b_le_413_div_250 : C41b ≤ ENNReal.ofReal (413 / 250 : ℝ)`. The body is compact and connected and admits the defined continuous rigid motion through the separated unit-width Z corridor. The verified theorem depends on standard axioms `[propext, Classical.choice, Quot.sound]`. No sorryAx or native_decide axiom at the endpoint. This certifies Uyar's 1.652 result, not the NIGHTFALL 1.651 computer-assisted extension.

Final build log SHA256: c28981c2c17429a721f2594a0e0c602fb2aeda1e82e93c68d778895481a19ef7.
Final endpoint kernel log (empty because successful invocation is silent) SHA256: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855.
Verify.lean SHA256: 9de2bcf323958421b8a9b67ebc86e30a381f3fd522ab5893addd1eb2331509cb.
