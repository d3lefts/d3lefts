# The spanning-weight lower bound

23 December 2026. Author: Devin J. Wright. AI assistance: statements restated, proofs and
checks drafted with Claude (Anthropic). No outside human review.

Supports *The Geometry of Statistics*. The result is the lower bound in the
certificate–observability correspondence (`CORRESPONDENCE.md`, owned by the Geometry of
Statistics task). It is restated here from a summary of that file, so **the definitions
below still have to be compared with the original**.

## Statement

For a binary linear code C, let σ(C) be the least w such that the codewords of weight at
most w span C. For every code C and every unit phase ζ on it, the memory
ψ_ζ = |C|^(-1/2) Σ ζ(c)|c⟩ is not determined among density matrices by its marginals on
fewer than σ(C) sites. So K(ψ_ζ) ≥ σ(C).

**Proof.** Let k < σ(C). The codewords of weight at most k span a proper subcode E. Choose
a character χ of C that is trivial on E and not on C. A k-site marginal only sees entries
(x, y) with x − y supported on k sites; then x − y ∈ E, so χ(x) = χ(y). Hence ψ_ζ and
ψ_ζχ have the same k-site marginals, and they are different states. ∎

## Lean

Definitions and frozen propositions are in `project/SWStatements.lean`, proofs in
`project/Main.lean`. States, marginals and UDA come from the Geometry Before Coherence
model; `GBCFiniteCore`, `GBCModel`, `DSStatements`, `DSBasic` and `DSDetermination` are
unchanged copies from draft PR 1384 (a replay unit is one project directory).

| Endpoint | Content |
|---|---|
| `spanLower` | K(ψ_ζ) ≥ σ(C), every code and every phase |
| `phaseTwin` | below σ(C) the competitor is another phase memory on the same code |
| `hyperplane` | σ(C) is the maximum relative distance over the hyperplanes of C (C ≠ 0) |
| `subcode` | σ(C) bounds the relative distance of every proper subcode |
| `distance` | d ≤ σ(C), with equality for distance-saturated codes |

`distance` and `spanLower` together give Theorem DS(a) again. No hypothesis is assumed
from the literature.

Checked by the pinned certification workflow in receipt mode, run
[51403897346](https://github.com/d3lefts/d3lefts/actions/runs/51403897346), commit
`53199d85`: all modules compiled and kernel-checked, the five endpoints matched their
frozen propositions, and each depends only on `propext`, `Classical.choice` and
`Quot.sound`.

**Not covered:** the worst-phase formula max(σ, h_D) for intersecting codes, the tensor
laws, and any link from σ to edit certificates.

## Exact check

`check_span_weight.py` (output in `check_span_weight.out`) tests the statements, not the
proof, on random codes: σ from spans against the hyperplane maximum, the twist just below
σ and its absence at σ, and exact marginal matrices for n ≤ 6. It also confirms that the
false claim "no twist at σ − 1" fails on every code.

## Prior work

The argument is elementary and no priority is claimed. For the uniform phase the state is
a stabilizer state, and Wu et al., *Determination of stabilizer states*
(arXiv:1503.05421), prove that such states are determined among all states by the
marginals on the supports of independent stabilizer generators. The full priority check
of the correspondence is separate and still open.
