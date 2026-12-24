# Real Conditions certificates

Lean proofs of statements used in *Real Conditions, Possibilities, and Probabilities* (in preparation).

Devin J. Wright conceived and directed the research, coordinated the AI systems used, and reviewed the work. Claude assisted with the mathematics and wrote the Lean proofs in the `RC*` files.

- `project/RCStatements.lean`: the exact statements, one `claim…` proposition per result.
- `project/RCMain.lean`: a proof of each statement.
- `REPLAY_UNIT.json`: the typed replay unit. It fixes the SHA-256 of the statement file and of every source it reaches, and matches each endpoint to its proposition.

| Endpoint (`Nightfall.RealCond.…`) | Result |
|---|---|
| `scalarExtension` | 2.4 |
| `reduction` | 3.1(a) |
| `collision`, `defectSequence`, `duality` | 3.2(1), 3.2(2) exact sequence, 3.2(3) |
| `monotone`, `threshold`, `gap` | 3.4, 3.5, 3.7 |
| `momentDuality`, `distanceBound`, `oddRealized` | 4.1, 4.2 distance bound, 4.3(a) |
| `blindness`, `evenCodeThreshold`, `chain` | 4.5, 4.6, 4.7 |
| `linearObstruction`, `positiveObstruction` | 5.2 |
| `transport`, `lawTransport` | 6.3 |

No classical result is assumed as a hypothesis. The other results of the paper are not proved here.

## Copied sources

- `project/Nightfall/**`: from branch `claude/rcpp-lean-20261223` (cc6f1dcb), the import closure needed here. One edit: `Nightfall/RCPP/HomogeneousObstruction.lean` also imports `RCCompat`, which supplies a lemma missing from this repository's pinned Mathlib.
- `GBCFiniteCore`, `GBCModel`, `DSStatements`, `DSBasic`, `DSDetermination`, `SWStatements` and `SWMain` (there `Main.lean`): from `../span-weight-lower-bound-20261223/project`, unchanged.

## Check

Run the `nightfall-certify` workflow with this folder's `REPLAY_UNIT.json` and mode `receipt`. No person outside the project has reviewed these proofs.
