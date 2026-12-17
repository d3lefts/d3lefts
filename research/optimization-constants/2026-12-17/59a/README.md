# 59a (bidisc Bohr radius K_2): lower bound 0.302825260034 from a degree-14 certificate

## Claim

K_2 >= r = 5202498353 / 2^34 = 0.302825260034296661615...

| Compared with | Value | Gain |
|---|---|---|
| NW2026-59a (current table entry, degree 12) | 0.302825198405 | +6.163e-8 |
| Kaw2026-59a (degree 12) | 7471/24671 = 0.3028251793604 | +8.067e-8 |
| Feng2026g upper bound | 0.302825279490988 | 1.946e-8 left |

This closes 76% of the gap between the previous lower bound and the upper bound.

## What is new and what is inherited

- **New:** the first degree-14 truncated Agler–Herglotz certificate (N = 120 monomials, 2 main LMIs of size 120 and 234 matrix-cube LMIs of size 240, counting both axes). Previous certificates stop at degree 12. This is a new witness, not a re-tuned degree-12 one.
- **New:** a rounding step (`tools/polish59.py`). With the solver's P_m, Q_m, Z_m held fixed, Z_0 is re-optimized as one 120x120 SDP (Clarabel), then rounded to the 2^-48 grid with a 2e-12 diagonal repair. Without it the raw solver output overshoots the budget by 1.2e-6.
- **Inherited, unchanged:** the method and the phase-free matrix-cube reduction (Abi-Farah, AF2026); the certificate format, the SCS formulation and the warm-start lift (Kirschenman, Kir2026, MIT); Newman's discrete-Parseval tail ||H_n||_1 <= 2 sqrt(n); and both verifiers.

## Certificate

`certificate/k14_5202498353-17179869184.json.xz` uses Kirschenman's format with K = 14, scale 2^48 and tail "newman".

- B = 70368729025991/70368744177664 = 0.999999784681776...
- Tail bound: sum_{n>=15} 2 sqrt(n) r^n <= 1.860714357e-7
- Slack: 1 - B - tail >= 314034994881598457/10737418240000000000000000 = 2.9247e-8 > 0, computed exactly.

The radius is dyadic, so the same certificate converts exactly into Kawane's integer format (`tools/kawfmt.py`).

## How it was checked

1. **Kirschenman's `verify_stdlib.py`** (unmodified, sha256 739c15da...). It does exact interval LDL on every LMI, plus the exact tail and B check. Result: PASS.
2. **Kawane's `verify_c59a_k12.py`** (unmodified, sha256 1bf2aaf8...). It runs on the same certificate after conversion. It computes an exact integer congruence G = V M V^T and checks strict diagonal dominance, with zero floats. Result: PASS, with Main margin >= 0.9999999999, all 117/117 cubes margin >= 0.9999986, and exact slack 2.92468e-8.
   - The converter builds V from float Cholesky factors. That only produces the hint. Soundness rests on Kawane's exact check.
3. **Negative controls** (`tools/negctl59.py`). Each of these five tampered copies must be rejected by verifier 1:
   - radius raised by 2e-8
   - radius 0.302825280, which is above the upper bound
   - B lowered by 1e-7
   - one Z_m entry and its swap partner changed
   - one top-degree Z_0 diagonal and its partner changed

   All five are rejected at an LDL pivot (`logs/clean_replay_from_zip.log`).

Two different authors wrote these verifiers, and both share the same mathematical reduction (AF2026 / Kir2026). Neither is outside human review of this result.

**Context, not part of the proof.** `tools/ext59.py` computes the degree-K "ceiling", the radius where the extremal Herglotz function's truncated sum plus Newman's tail reaches 1. The ceilings are 0.302825202 at K = 12 and 0.3028252717 at K = 14. The certificate sits 1.17e-8 below its degree's ceiling.

## Replay
The certificate is split into seven parts for transport. The replay joins them and verifies the original SHA-256 before decompression.

```
./replay.sh        # JOBS=4 by default; ~18 min on 4 cores, ~4 GB RAM, python3 + numpy
```

The script checks SHA256SUMS, runs both verifiers, then runs the negative controls.

## How the certificate was found (not needed to verify)

`solver/run14.sh` uses Kirschenman's unmodified `solve.py`/`warmstart.py` with SCS 3.3.2.

1. Lift from his degree-10 certificate (`solver/k10_4192-13843from9.json.xz`, from his pinned repo).
2. Run two warm-started chunks of 800 iterations at r = 5202498353/2^34.
3. Run `tools/polish59.py`.

The radius has to be dyadic for the Kawane-format conversion.

## Credit and licences

- Method: B. Abi-Farah (AF2026).
- Solver, certificate format and `verify_stdlib.py`: W. Kirschenman (Kir2026), MIT. The licence is in `verifiers/kirschenman/` and `solver/`.
- `verify_c59a_k12.py`: R. R. Kawane (Kaw2026-59a), Apache-2.0. The licence is in `verifiers/kawane/`. The file is unmodified.
- Earlier degree-12 bounds: G. Du (Du2026-59a), Kawane (Kaw2026-59a), D. Wright (NW2026-59a).
- Upper bound: Feng2026g.
- New files (`tools/*.py`, this README) are by Devin Wright (NIGHTFALL) with Claude (Anthropic). AI help: Claude ran the search, wrote the new tools and ran every check listed above.

## Pinned inputs

- Kirschenman `willk30/optimization-certificates` @ c1ead4cfdde623a57d3a60f8b8abe56337095927 (c59-bohr-lower/)
- Kawane `mrsoarer-rgb/optimization-constants-replays` @ 762fbc59b3cc63967b1ce7e348627f3997d77458
- Checksums for every file are in SHA256SUMS.

Environment used: Python 3.13.18, numpy 2.5.3, scipy 1.18.1, scs 3.3.2, cvxpy 1.9.4, clarabel 0.11.1.

Devin Wright (NIGHTFALL) personally reviewed the result, references and supporting material. AI assisted with the work. Independent third-party replay is welcome.
