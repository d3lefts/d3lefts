# Lean proofs for The Geometry of Statistics

23 December 2026. Author: Devin J. Wright, who conceived and directed the research, coordinated
the AI systems and reviewed the work. Claude (Anthropic) assisted by drafting the
statements, proofs and checks.

Numbers are those of draft v0.4 of the manuscript. For a binary linear code C, σ is the least w
such that codewords of weight at most w span C, h_D is the same number for the dual code, d is
the minimum distance and r the dimension. C is *reached* if its codewords of weight at most σ
that meet every nonzero codeword span C. The determination order of a state is the least k at
which its marginals on at most k sites fix it among all density matrices.

## Statement list

All names are in the namespace `Nightfall.GeometryOfStatistics`. The proposition proved by
`name` is `claimName` in the statement file of its unit.

| Paper | Lean name | Content | Unit |
|---|---|---|---|
| Theorem 3.8 | `dualNeverBinds` | on a reached code h_D ≤ σ, except on the [3,2,2] pattern, where σ = 2 and h_D = 3 | Exact |
| Example 7.7 | `hypothesisNeeded` | a phase on the full code of length 2 with order 2 although max(σ, h_D) = 1 | Exact |
| Remark 7.8 | `constantPhase` | the constant phase and every sign character have order max(σ, h_D), for every code | Exact |
| Proposition 7.9 | `rigidity` | affinely independent codewords: every phase is local, with order max(σ, h_D) | Exact |
| Theorem 7.10 | `exactLaw` | on a reached code every phase has order σ, or 3 on the [3,2,2] pattern | Exact |
| Theorem 8.1, for reached codes | `criterionReached` | every phase has order d exactly when σ = d and h_D ≤ d | Exact |
| Corollary 8.2 | `certificates` | the certificate threshold is d, and when it equals the order | Exact |
| Proposition 9.3 | `tensorReached` | products of two reached codes are reached, with the resulting order | Exact |
| Theorem 13.1 | `classicalOrder` | order of the uniform law on C among all laws: the larger of h_D and the covering radius of the dual | Classical |
| Corollary 13.2 | `classicalQuantum` | comparison of the classical and quantum orders on reached codes | Classical |
| Proposition 13.3 | `classicalStability` | stability of the uniform law under approximate marginals | Classical |
| Section 12, definition | `traceDistance` | the variational trace distance used here is half the trace norm | Hamiltonian |
| Proposition 11.2 | `localSymmetries` | the twisted shifts and checks: local, unitary, and they fix the state | Hamiltonian |
| Theorem 11.4 | `parentGap` | the parent Hamiltonian: locality, unique ground state, gap at least 1 | Hamiltonian |
| Theorem 12.1 | `stable` | stability of phase states under approximate marginals | Hamiltonian |
| Theorem 12.2 | `threshold` | sharpness of the threshold | Hamiltonian |
| Corollary 12.3 | `certify` | certification from local expectation values | Hamiltonian |
| Proposition 12.4 | `recovery` | the phase is recovered from the marginals | Hamiltonian |

Two additions that are not numbered in draft v0.4:

| Addition | Lean name | Content | Unit |
|---|---|---|---|
| Lower bound for the factor in 13.3 | `factorLaw`, `factorNeeded` | for even r > 0 and k ≥ 1, every constant c with TV ≤ c·T_k at order k is at least (1 − 2^(−r)) 2^(r/2) (2^k − 1)^(−1/2) | Factor |
| same, case (a) | `factorSimplex` | the simplex code [2^r − 1, r], r ≥ 2, has classical order 3; there c ≥ (1 − 2^(−r)) 2^(r/2) / √7 for even r | Factor |
| same, case (b) | `factorCopies` | m ≥ 3 copies of the [7,3,4] simplex code have length n = 7m and classical order m; there c ≥ (1 − 2^(−3m)) 2^(n/7) for even m | Factor |
| Pass/fail test for a phase state | `passFail` | one random local term per copy; (n + r) log(1/δ)/ε copies suffice for fidelity 1 − ε, and the phase state always passes | PassFail |

In `certify` and `passFail` the measurement outcomes are random variables whose means are the
quantum expectation values; that rule enters as a hypothesis on the outcomes.

No result from the literature is assumed.

## What checked them

The pinned certification workflow in receipt mode. In each run every module of the unit was
compiled and kernel-checked, each endpoint matched its frozen proposition, and the axiom audit
found only `propext`, `Classical.choice` and `Quot.sound`.

| Unit | File | Statements | Endpoints | Run | Commit of the run |
|---|---|---|---|---|---|
| Exact | `REPLAY_UNIT_EXACT.json` | `GSExactStatements` | 8 | [51427762145](https://github.com/d3lefts/d3lefts/actions/runs/51427762145) | `46f3b7b1` |
| Classical | `REPLAY_UNIT_CLASSICAL.json` | `GSClassicalStatements` | 3 | [51428911383](https://github.com/d3lefts/d3lefts/actions/runs/51428911383) | `6c03f44c` |
| Hamiltonian | `REPLAY_UNIT_HAMILTONIAN.json` | `GSHamiltonianStatements` | 7 | [51431812624](https://github.com/d3lefts/d3lefts/actions/runs/51431812624) | `178fa592` |
| Factor | `REPLAY_UNIT_FACTOR.json` | `GSFactorStatements` | 4 | [51485299627](https://github.com/d3lefts/d3lefts/actions/runs/51485299627) | `a71b7356` |
| PassFail | `REPLAY_UNIT_PASSFAIL.json` | `GSPassFailStatements` | 1 | [51486283799](https://github.com/d3lefts/d3lefts/actions/runs/51486283799) | `a71b7356` |

The first three commits are on the branch `claude/project-thread-xpuib5`; the modules of those
units are byte-identical here.

A run checks the Lean statements. Whether they say what the manuscript prints has to be read
side by side.

## Shared modules

`DS*`, `GBC*`, `SW*`, `Main`, `OrderMain` and `TensorMain` are unchanged copies from
`../span-weight-lower-bound-20261223/project`, which also holds the proofs of Theorems 5.2 to
7.5, 8.1 for intersecting codes, 9.1 and 9.2.

## Not covered here

2.2, 3.5, 9.4, 14.1, 14.2, 15.1 and 15.2. Results 3.2, 3.3, 3.6 and 3.7 are in a separate Lean
package.
