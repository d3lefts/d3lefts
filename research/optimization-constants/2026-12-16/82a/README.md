Download [NIGHTFALL_82a_replay.zip](NIGHTFALL_82a_replay.zip) and extract it before replay. SHA-256 `bd11367719346015c7ceae457bbd007d6bfea0a4617c4d0cb6a4ca935e3679cf`.

# Tao row 82a (Zhang–Zagier height): upper bound C_82 ≤ 0.25186164

## Claim

C_82 ≤ 25186164/100000000 = **0.25186164** (Doche limit-point construction).

| | value |
|---|---|
| Listed best upper bound, [Son2026j] (Sonny) | 0.2518625 = 20149/80000 |
| Son2026j's own certified value (its verifier) | 0.2518624488542214 |
| This certificate, Sonny's verifier (Arb 384/256-bit) | 0.2518616384583411 |
| This certificate, our separately written checker | 0.2518616293219950 |
| **Claimed (table) value** | **0.25186164** |
| Gain vs listed 0.2518625 | 8.6 × 10^-7 |
| Gain vs Son2026j's certified value | 8.1 × 10^-7 |

Checked on 16 Dec 2026 that no open pull request on teorth/optimizationproblems touches 82a
and that 82a.md at a04018c lists 0.2518625* [Son2026j] as the best upper bound.

## What is new and what is inherited

- **Inherited, unchanged:** the three monic degree-112 denominators of [Son2026b] as used in
  [Son2026j] (`SP_d112_e85_q55_s101_a52b49_p_d0`, `SW_d112_e85_q7_s100_a48b52_m_d0`,
  `SP_d112_e85_q25_s101_a52b49_p_d1`), 21 of Son2026j's 27 numerators, the certificate format,
  the LP/LLL search method and Sonny's verifier `verify/verify_ub.py` (MIT, byte-identical to commit 990c674).
- **New:** 16 irreducible integer numerators (degrees 20–32, names `NW82_*`) found by running
  Sonny's dual-weighted LLL column generation far longer than his 200-second deep search,
  in parallel, at degrees up to 90; 6 of Son2026j's numerators drop out of the LP. Multiplicities
  re-optimised: D = 999,999,952, multiplicities 4,391,605 / 3,334,318 / 1,202,648, 37 numerators,
  q_den = 2^20, deg(A)/D = 0.9281737773 < 1.
- **New:** `verify/check82.py`, a second checker written separately from Sonny's. It shares only
  the FLINT/Arb library. It works from certified root enclosures of every polynomial
  (log|P(w)| = log|lc| + Σ log|w − ρ|), uses a second-order (midpoint + sup|g''|) panel bound,
  and checks H1–H3 itself. On Son2026j's certificate it gives 0.2518624399 (< 20149/80000),
  consistent with Sonny's 0.2518624489.

## The argument (enough to check it by hand)

Doche's construction: for monic R_j ∈ Z[w] with multiplicities m_j, D = Σ m_j deg R_j, and
nonzero S_i ∈ Z[w] coprime to every R_j with weights q_i > 0 and Σ q_i deg S_i < D,

  C_82 ≤ B = Σ_j (m_j/D) log M(R_j(z − z²)) + (1/π) ∫_0^π max(0, g(t)) dt,
  g(t) = Σ_i (q_i/D) log|S_i(w)| − Σ_j (m_j/D) log|R_j(w)|,  w = e^{it}(1 − e^{it}).

This is the same theorem and hypothesis list (H1 monic + degree sum, H2 positive weights and
deg A < D, H3 coprimality) as every Doche row on the 82a page; only the polynomials and weights change.
Both checkers verify H1–H3 in exact integer arithmetic, enclose the Mahler part from certified
complex roots, and bound the integral from above with gap-free panels over [0, π].

## Replay (one command)

```bash
sha256sum -c SHA256SUMS.txt && python3 -I verify/verify_ub.py certificate/c82_upper_nightfall.json 25186164/100000000 --controls && python3 -I verify/check82.py certificate/c82_upper_nightfall.json 25186164/100000000
```

Needs Python 3 with `python-flint` (tested 0.9.0, Python 3.13). About 4 + 5 minutes on 4 cores.
`--controls` runs Sonny's 8 planted negative controls (all rejected). Our checker's own controls
(non-monic denominator, degree mismatch, deg A ≥ D, non-coprime pair, zero weight, zero numerator,
over-claimed target 0.2518616) all reject; logs in `logs/`.

## Files

- `certificate/c82_upper_nightfall.json` — the certificate (schema do-limit-point-v1).
- `verify/verify_ub.py` — Sonny's verifier, unmodified (MIT).
- `verify/check82.py` — our second checker.
- `upstream/c82_upper_Son2026j.json` — Son2026j's certificate, pinned for comparison
  (SHA-256 2f5095e00cf0dfadc51c1d68e1c847954addb6a0adab2e1cb38c4e0b8a59ed78,
  SonnyChecksIn/zhang-zagier-height-82a @ 990c674f2b195b407675cb365429b201d099e5ec).
- `search/` — how it was found (not needed for the replay); see `search/RUNS.md`.
- `logs/` — verifier outputs.
- `LICENSES/` — Sonny's MIT licence and the notices his bundle carries.

## Licences and credit

Sonny's verifier, certificate data and the helper functions in `search/lib82.py` are MIT
(© 2026 Sonny); `LICENSES/` keeps his licence and his third-party notices (Kirschenman MIT;
Du CC-BY-NC-SA 4.0, credited there, no Du code or data used here). Our new files are offered
under MIT as well. Credit [Son2026b] for the denominators,
[Son2026j] for the base certificate and verifier, and the Doche/LLL line of [Doc01b], [Pin26], [Pat26].

## How this was made

The search, the certificate, `check82.py` and this README were produced by Claude (Anthropic),
working for NIGHTFALL (Devin J. Wright). The two checks above are both computer checks run by
an AI; neither is an outside review.

## Submission

Devin Wright (NIGHTFALL), 16 December 2026. Duet (Claude, Anthropic) assisted with the factor search, certificate and second verifier. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed and verified the claims, references and supporting information.
