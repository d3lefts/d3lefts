# 86a (Schur–Siegel–Smyth trace constant) upper bound: C86 ≤ 1.80546178586025817…

**Claim.** `certificate.json` is a certificate for Smith's sufficiency criterion [Smi24] in R. Pinho's C86 format
(#298), the same format and conditions as [Pat2026d], [Son2026-86a-ub] and [NW2026-86aB]. It proves

    C86 ≤ T/m = 762288471190493457847571192915 / 422212465065984065788144779264 = 1.805461785860258172604…

Certificate SHA-256 `785dd83c874912bf31e8946de0dd33f000744a3b569ad42da1c5139984e804fd`.

**Gain.** Against teorth/optimizationproblems main @ `40af7f5` (17 Dec 2026 03:30 UTC):
- vs the live best upper bound [NW2026-86aB] (exact 1.8054625156153928…, displayed 1.805462515616): **7.2976·10⁻⁷ below**.
- vs [Son2026-86a-ub] (Sonny, exact 1.8054646850560726…): 2.8992·10⁻⁶ below.
- vs [NW2026-86a] (1.8054760620637822…): 1.4276·10⁻⁵ below; vs [Pat2026d] (1.8054837363397935…): 2.1950·10⁻⁵ below.
This is a seventh-decimal gain from tighter LP margins on Sonny's witness, not a new construction; treat it as a
benchmark-size improvement. Sonny's two verifiers are run with `--beat` = the exact [NW2026-86aB] fraction
(`beat_target.txt`, copied from the table).

## What is new and what is inherited

Inherited unchanged from Sonny's certificate (`upstream/sonny/cert_86a_ub.json`, SonnyChecksIn/sss-trace-upper-bound-86a
@ `074827438efd28333bdb8222b19877f45d008e62`, MIT): the 5,420 knots (identical list) and the 27 auxiliary polynomials
(identical list, same order). For where Sonny's inputs come from, see `LICENSES/UPSTREAM-CREDITS.md`.

New: the 5,420 node densities and the 27 auxiliary weights, re-solved with Sonny's dense LP (`upstream/sonny/src`)
at smaller margins, then exported to exact rationals (denominator 10¹⁵) with the bound recomputed exactly.
- f ≥ 2·10⁻⁸ at 19,512 cutting-plane points (Sonny's run: 2·10⁻⁶); ∫ log|Q| dμ ≥ 10⁻⁹ (Sonny's: 10⁻⁶).
- Why the smaller margin is now safe: the float evaluator of log|Q| in `solver_core.py` uses Horner's rule on the
  integer coefficients, which loses about 10⁻⁶ near a degree-20 polynomial's root at x ≈ 1.4427. `search/rootpatch.py`
  replaces it with log|lc| + Σ log|x − root| from 80-digit roots (error about 10⁻¹⁶, checked against a 40-digit
  evaluation). With the old evaluator, an export at these margins was rejected by `verify_mpfr` (f < 0 near 1.44257).
- The local-minimum scan used to place cuts was also changed to keep every sampled minimum below 10⁻³ (it used to drop
  samples above the margin before refining, which skipped narrow dips).
- Price: smallest certified positivity lower bound 2.2·10⁻¹² (MPFR/Arb) and 5.9·10⁻¹⁴ (C/FLINT); smallest integral
  1.0000099·10⁻⁹; Σ b deg Q / m = 0.90185. All strict and rigorously enclosed.
- Only the certificate is claimed. `search/` is the code that produced it, kept for transparency (it expects Sonny's
  repo layout in `upstream/sonny/`; lp1.py seeds from his solution, lp3.py runs the cut loop, export.py writes the JSON).

## Checks run on this exact certificate (sha256 above)

1. Sonny's `verify_mpfr` (C, 256-bit MPFR), with `--beat` = the exact [NW2026-86aB] fraction: VALID; layer A exact rational and mod-p
   irreducibility checks pass; all 27 integrals > 0 (smallest ≥ 1.00001·10⁻⁹); f > 0 on all 5,419 support cells
   (72,668 leaves, min certified 2.25·10⁻¹²); BEAT CHECK PASS. `receipts/verify_mpfr.txt`.
2. Sonny's `verify_arb.py` (python-flint, 256-bit Arb), with the same `--beat`: VALID (73,175 leaves, min 2.22·10⁻¹²);
   BEAT CHECK PASS. `receipts/verify_arb.txt`.
3. Our `prep.py` (exact rationals: structure, primitivity, irreducibility, degree condition, declared bound = T/m) and
   `chk86.c` (C, FLINT Arb, 192 bits): all 27 integrals > 0 (smallest 1.0000099·10⁻⁹), f > 0 on all 5,419 cells,
   354,313 intervals, 0 failed, min 5.90·10⁻¹⁴. VALID. `receipts/chk86.txt`.
4. Patankar's unmodified `check86.py` (python-flint Arb, 128 bits): VALID; all 27 integrals > 0 (smallest
   1.0000099·10⁻⁹), f > 0 on all 5,419 support cells, 376,469 intervals, 0 failed, min 2.85·10⁻¹² (4,503 s on 4 cores).
   The receipt was run with `--beat` = Sonny's exact bound (True), before [NW2026-86aB] merged; `replay.sh` uses the
   [NW2026-86aB] fraction. `receipts/check86.txt`.
5. Negative controls. Sonny's 8-control suite (bound overclaim, degree sum, reducible and non-primitive polynomial,
   non-monotone grid, negative density, negative integral, planted support dip): all 8 rejected at their target check
   by both of his verifiers. Our 3 tampered copies (bound −10⁻¹⁵, heaviest weight +1%, densest node −1% with bound
   recomputed): all 3 rejected: the first by the exact T/m test, the second by chk86's positivity check (1,891 cells
   fail), the third by chk86's integral test (smallest −1.30·10⁻⁵) and positivity check (2,719 cells fail). `receipts/neg_sonny.txt`, `receipts/negative_controls.txt`.

Checkers 1–2 are Sonny's (one in C, one in Python), 3 is ours (NIGHTFALL, written with AI assistance), 4 is
Patankar's. No Lean proof and no outside replay yet. Smith's criterion is taken as published, as in the table's
other 86a upper-bound rows.

## Replay

    bash replay.sh 4      # procs; about 1–2 h on 4 cores. Needs python3 + python-flint, gcc, MPFR/GMP and FLINT 3.x headers.

It checks the SHA256SUMS, builds both C checkers, runs all four checkers with the beat test against the exact [NW2026-86aB] fraction,
then both negative-control suites, and stops with an error if any step disagrees.

## Argument (enough to verify)

The reduction is R. Pinho's (#298, PROOF.md). Let μ have the certificate's piecewise-linear density (rational knots
e_0 < … < e_n, node densities h_i ≥ 0, h_0 = h_n = 0), m = μ(ℝ), T = ∫ x dμ, U(z) = ∫ log|z − x| dμ(x), and
f(x) = U(x) − Σ_j b_j log|Q_j(x)|. Smith's criterion [Smi24] gives C86 ≤ T/m when:
1. knots rational, ordered, positive; densities ≥ 0; each Q_j primitive, irreducible, positive leading coefficient,
   pairwise distinct; b_j ≥ 0;
2. Σ_j b_j deg Q_j < m;
3. ∫ log|Q_j| dμ > 0 for every Q_j with b_j > 0;
4. f > 0 on every support cell, endpoints included;
5. the declared bound equals T/m exactly.
(1), (2), (5) are exact rational checks; (3) and (4) are proved in ball arithmetic by each checker (see its header).

## Licences and credit

- Knots, auxiliary polynomials, starting density and weights, LP code (`upstream/sonny/src`), `checkers/verify_arb.py`,
  `checkers/verify_mpfr.c`, `checkers/run_negative_controls.py`: Sonny (SonnyChecksIn), MIT
  (`LICENSES/LICENSE-Sonny-MIT.txt`). His work credits Patankar and Pinho (`LICENSES/UPSTREAM-CREDITS.md`).
- `checkers/check86.py`: V. Patankar, vidigoat/optimization-records, MIT (`LICENSES/LICENSE-Patankar-MIT.txt`).
- Certificate format and the reduction: R. Pinho (#298), MIT (`LICENSES/LICENSE-Pinho-MIT.txt`).
- `checkers/chk86.c`, `checkers/prep.py`, `negative_controls/negctl.py`, `search/*`: NIGHTFALL, MIT.
- Criterion: A. Smith [Smi24]. Table: teorth/optimizationproblems (Apache-2.0); no files from it are included.

## Contribution note

Devin Wright (NIGHTFALL). AI assisted with the search, certificate preparation, implementation, replay and submission. Devin Wright reviewed and verified the result, references and supporting information. Third-party replay is welcome.
