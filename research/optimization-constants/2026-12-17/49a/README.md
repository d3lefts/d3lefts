# 49a lower bound: C_49a > 1.571635112267

**Claim.** For the Erdős–Szemerédi 3-sunflower-free capacity (constant 49a of
`teorth/optimizationproblems`),

    C_49a = limsup f(n)^(1/n) > 1571635112267 / 10^12 = 1.571635112267,

and (1571635112267/10^12)^n < f(n) for all large n. The certified bound is the
12-digit floor of ρ(M)^(1/15) = 1.5716351122732326… for the automaton in `witness/`.

**Gain.** Current record on `main` (94959b2) is G. Du's [DuC492026b] 1.571634061627*.
New bound is higher by 1.0506e-6 (same 10-state, 15-bit framework; the rate of Du's own automaton is
1.5716340618854, so no certificate from it can reach the new value).

## What checked it
- **Lean 4.36.0 + Mathlib (Du's pinned rev fc4f59e5)**: Du's proof project, unchanged
  apart from `C49a/Data.lean` (regenerated from the witness) and the bound literal in
  `Challenge.lean`, `C49a/Defs.lean`, `C49a/Proof.lean`. `lake build` succeeds
  (`lean/BUILD_LOG.txt`, 77 s on 4 cores after Mathlib); `#print axioms` on
  `C49aSunflower.c49a_sunflower_lower_bound` gives `propext, Classical.choice, Quot.sound`.
  The kernel checks every edge-word triple (`decide +kernel`), so this is the primary check.
- **Python checker** `checkers/check2.py` (stdlib, binary tries): 10,397 ordered edge
  triples with allowed sources, 0 violations.
- **C checker** `checkers/aut.c` (different algorithm: ternary lookup tables): 0 violations,
  ρ = 881.608652452055.
- **Exact certificate** `checkers/check_cert.py`: integer sub-eigenvector, P/Q =
  88160865240715/10^11 ≤ ρ, start-up cover with K0 = 1, and
  1571635112267^15 · 10^11 < P · 10^180 — all in Python integers, M recomputed from the words.
- **Negative controls** (`negative-controls/`): 5 tampered automata rejected by both
  checkers; bound + 1e-12 rejected by `check_cert.py` and by Lean (`rate_ineq_ok`);
  a tampered automaton with its own valid rate certificate rejected by the Lean kernel.

These are machine checks run by Claude.

## Replay

    sh replay.sh          # ~1 min: checksums, provenance, both checkers, exact cert, controls
    LEAN=1 sh replay.sh   # also builds the Lean proof (needs elan; Mathlib cache or source build)

## What is new vs inherited
Inherited from Du (pinned `math-optimization-problems/c49a-sunflower-capacity@a7563fda`):
the 10 states, all 2,593 edge words on his 40 edges (none removed), the walk/gluing
argument and all Lean files except `Data.lean`.

New (`checkers/provenance.py`):
- **Allowed relation.** Du's relation has 84 ordered state triples that no walk can reach
  from the start triples. Replacing a relation by its forward closure keeps the
  layer condition and frees words that were only blocked by those unreachable triples.
  Final relation: 715 ordered triples (kept 571 of Du's 625, dropped 54, added 144);
  it equals its own forward closure.
- **664 new edge words** on 18 edges (9 of them new edges), mostly out of states 6, 8, 9
  (e.g. 8→9: 6 → 140 words, 9→9: 0 → 131, 9→2: 0 → 107), found by alternating greedy
  insertion under the closure relation and under the largest valid relation.
- `M` changes in rows 3, 6, 8, 9 (see `witness/certificate.json`).

## Files
- `witness/automaton.txt` — states, allowed triples, edge word lists (15-bit, LSB first).
  Format: `n`; `#triples`; triples; `#edges`; lines `i a count w1 … wcount`.
- `witness/certificate.json` — M, sub-eigenvector, P, Q, K0, D, bound.
- `lean/` — Lean project (Du's, with our `Data.lean` and bound).
- `inputs/` — Du's pinned `Data.lean`, its extraction `du-automaton.txt`, extractor scripts.
- `checkers/` — `check2.py`, `aut.c`, `check_cert.py`, `rate.py` (finds the certificate),
  `gen_lean.py` (writes `Data.lean`; on Du's automaton it reproduces his file exactly apart
  from the certificate numbers), `provenance.py`, `mkneg.py`.
- `SHA256SUMS.txt`, `LICENSE`, `NOTICE.md`, `THIRD_PARTY_NOTICES-upstream.md`.

## Argument (short)
Kirschenman/Du walk lemma: with a symmetric relation R on states containing all diagonal
triples, the start triples {000, 001, 111} (first bit) and none of the 011 end triples, and
edge word families such that for every R-allowed source triple (i,j,k) and words x,y,z on
edges (i,a),(j,b),(k,c) with equal pairwise intersections (no coordinate with exactly two
ones) one has R(a,b,c), and a=b=c forces i=j=k and x=y=z, the walks of length k give a
strongly 3-sunflower-free family of size count(M, finish, k) on 15k+2 points. A positive
integer vector v with P·v ≤ Q·Mv gives count ≥ c·(P/Q)^k, hence C_49a ≥ (P/Q)^(1/15) >
1571635112267/10^12. Lean proves all of this from `Data.lean`; the two scripts re-check the
finite hypotheses independently.

## Licence and credit
CC BY-NC-SA 4.0 (ShareAlike from Du's project). Framework, Lean proof and base automaton by
G. Du, adapting Will Kirschenman (CC BY-NC-SA 4.0 / MIT), with base edge data carrying
Manan Gupta's CC0 notice; see `NOTICE.md` and `THIRD_PARTY_NOTICES-upstream.md`.
Search, certificate and checkers prepared with AI assistance (Claude, Anthropic).

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
