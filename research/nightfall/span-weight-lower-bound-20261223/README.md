# Spanning weight and determination orders of code states

23 December 2026. Author: Devin J. Wright, who conceived and directed the research, set its
questions and standards, coordinated the AI systems and reviewed the work. Under that
direction Claude (Anthropic) drafted the statements, proofs and checks. Not yet reviewed by
anyone other than the author.

Lean proofs for *The Geometry of Statistics*. For a binary linear code C, σ is the least w
such that codewords of weight at most w span C, h_D is the same number for the dual code,
and d is the minimum distance. The determination order of a phase memory is the least k
at which its marginals on at most k sites fix it among all density matrices.

## What is proved

| Endpoint | Content | Unit |
|---|---|---|
| `spanLower` | order ≥ σ, for every code and every phase | A |
| `phaseTwin` | below σ the competitor is another phase memory on the same code | A |
| `hyperplane`, `subcode` | σ is the largest relative distance over hyperplanes, and bounds that of every proper subcode | A |
| `distance` | d ≤ σ, with equality for distance-saturated codes | A |
| `worstPhase` | if the codewords of weight ≤ σ that meet every nonzero codeword span C, the worst order is max(σ, h_D), also over Clifford phases | B |
| `everyPhase` | under the same hypothesis, if h_D ≤ σ then every phase has order σ | B |
| `intersecting`, `reached` | intersecting codes and distance-saturated codes both satisfy that hypothesis | B |
| `criterion` | for intersecting codes, every phase (equivalently the worst phase) has order d exactly when σ = d and h_D ≤ d | C |
| `tensorLaws` | under tensor products σ multiplies, h_D takes the maximum, and intersecting is preserved | C |
| `tensorPhases` | the resulting orders for products of two intersecting codes | C |

Codes are assumed nonzero where the statement needs it; see the statement files. No result
from the literature is assumed.

**Checked by** the pinned certification workflow in receipt mode. Every module was compiled
and kernel-checked, each endpoint matched its frozen proposition, and each depends only on
`propext`, `Classical.choice` and `Quot.sound`.

| Unit | File | Statements | Run |
|---|---|---|---|
| A | `REPLAY_UNIT.json` | `SWStatements` | [51403897346](https://github.com/d3lefts/d3lefts/actions/runs/51403897346) |
| B | `REPLAY_UNIT_ORDER.json` | `SWOrderStatements` | [51405739921](https://github.com/d3lefts/d3lefts/actions/runs/51405739921) |
| C | `REPLAY_UNIT_TENSOR.json` | `SWTensorStatements` | [51407203075](https://github.com/d3lefts/d3lefts/actions/runs/51407203075) |

The `DS*` and `GBC*` modules are unchanged copies from draft PR 1384, and the proof of
`worstPhase` generalizes its proof of DS(b).

**Not covered:** the link between d and edit certificates (proved separately in the
umbrella Lean package), codes outside the hypothesis of `worstPhase`, whether every phase
of an intersecting code needs h_D, and products of more than two factors as one statement.

## Exact checks

These test statements, not proofs.
- `check_span_weight.py`: σ against the hyperplane maximum on 2,000 random codes, with
  exact marginal matrices for 891 of them. The false claim that the bound fails at σ − 1
  is rejected on every code.
- `check_17_4_7.py`: a [17,4,7] code that is distance-saturated but not intersecting. So
  the intersecting-code theorem alone does not cover it; the common hypothesis does.

## Prior work

- For stabilizer phases, including the uniform phase, the order formula follows from known
  work: Zhou, arXiv:0803.2747, and Wu et al., arXiv:1503.05421.
- The worst-phase upper bound specializes the author's own Theorem 10.3 in *Branch to Find,
  Magic to Hide* v2.2 (doi:10.5281/zenodo.25079019), a written proof for every code: under
  the hypothesis used here its invariant h_η equals σ.
- The lower bound by σ and the tensor laws are elementary. No priority is claimed.
- The formula for arbitrary phases was not found in a search dated 23 December 2026. That
  search was not exhaustive. Its proof is short, and the general principle that a state
  fixed by its local supports is determined by its marginals is known (Chen et al.,
  arXiv:1110.6583; Karuvade et al., arXiv:1902.09481).
