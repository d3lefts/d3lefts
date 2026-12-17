# Tao 13b (Lebesgue universal covering constant): upper bound C_13b < 0.844083153299407

## Claim

There is a compact convex planar set Omega that contains a congruent copy of every planar set of
diameter at most 1, with

    0.84408315329940602 < |Omega| < 0.844083153299407,

so **C_13b < 0.844083153299407** (convention of the 13b page: infimal area of a convex universal cover for
diameter-1 sets; translations, rotations and reflections allowed, as in [Gu2026]).

The current table entry [NW2026-13bB] is C_13b < 0.84408315331 (its area is 0.84408315330640364537). This
update lowers the printed bound by 1.0593e-11 and the certified area by 6.998e-12. The gain is small: it comes from retuning Gu’s four-parameter family.

## What changed (new) and what is inherited

Inherited unchanged: Gu's construction, proof and checker (`upstream/gu/`), and the structure of our
[NW2026-13bB] retune: same proof, same checker, same second check, only the four free parameters and the
displayed constants that depend on them changed.

New: the parameters

    a            = 1262525626187626/10^16
    b0           = 338598786618164/10^16
    c0           = 1267253818731593/10^16
    tan(delta/2) = 67238848628481/10^15            (params.json)

The search used a numerical candidate for a constrained minimum to select nearby rational parameters with strict margins. Only the upper bound from this explicit cover is claimed here.

`PROOF.md` and `verify.py` differ from Gu's only in the parameters and displayed constants (`PROOF.md.diff`,
`verify.py.diff`). Compared with [NW2026-13bB], the changed displays are the parameters, the chord-lemma
margins m0 > 5e-13 and m2 > 4.9e-13 (were 9.9e-10 and 7.7e-10), the ray coefficients g_x.R and g_y.U, and the
area components. Every displayed constant enters the argument only through the strict inequality it states.

## How to replay (one command)

    sh replay.sh

Python 3.8+ standard library only, under two seconds. It (0) checks SHA-256 of the pinned upstream files,
(1) runs Gu's unchanged checker on Gu's parameters, (2) runs `verify.py` (main check), (3) runs the second
check, (4) runs ten negative controls. Our run is in `receipt_replay.txt`.

## What checked it

1. Main check: `verify.py` = Gu's checker (outward-rounded integer interval arithmetic at 1e-55, degree-24
   Taylor models with remainder for Gamma). All checks pass; area in
   [0.84408315329940602165, 0.84408315329940602166].
2. Second check: R. R. Kawane's independent clean-room replay of Gu's proof (`upstream/kawane`, written from
   PROOF.md without Gu's code; decimal 1e60 and binary 2^200 engines), with Gu-specific display thresholds
   replaced by the sign conditions the proof uses (`second_check/kawane_param.py.diff`). Both engines pass with
   area < 0.844083153299407.
3. Negative controls (`negative_controls.py`), all refused: claim tightened to 0.844083153299406; c0 + 1e-6;
   tan(delta/2) + 1e-5; b0 - 1e-6; Gu's parameters with the new claim; the same three tampers and the tight
   claim on the second check; and the previous record parameters [NW2026-13bB] with the new claim.



## Files

- `params.json` - the witness (four exact rationals and the claim)
- `PROOF.md`, `PROOF.md.diff` - the proof for these parameters, and its diff against Gu's
- `verify.py`, `verify.py.diff` - main checker, and its diff against Gu's
- `second_check/` - Kawane-based second checker, patched copy and diff
- `negative_controls.py`, `replay.sh`, `receipt_replay.txt`
- `upstream/gu/` - Gu's verify.py, PROOF.md, LICENSE (MIT), from FireflySentinel/optimization-constants-llm-experiment
  @ c9a9682a9bdf9cbc73a839953d35ef35eee84a81, lebesgue-universal-cover/
- `upstream/kawane/` - replay_c13b_lebesgue.py, LICENSE (Apache-2.0), from mrsoarer-rgb/optimization-constants-replays
  @ 06cf8e137608086f6bec1314662759cbb8b6d1f5, c13b-gu2026/
- `upstream/SHA256SUMS` - checksums of the pinned files
- `tools/` - search harness from [NW2026-13bB] and `pick_from_kkt.py` (how these parameters were chosen). Not
  needed for the replay.

## Licences and credit

Construction, proof and checker: Alex Gu [Gu2026], MIT licence (notice in `upstream/gu/LICENSE`, applies to
`verify.py` and `PROOF.md` here as derivatives). Second checker: Reid Ryo Kawane [Kaw2026-13b], Apache-2.0
(`upstream/kawane/LICENSE`; `second_check/kawane_param.py` is a modified copy, changes listed in its diff).
Earlier geometry of the slanted cuts and arcs: Gibbs [Gib2018], Sprague, Pál. Previous retune: [NW2026-13bB].

## How to verify

1. Run `sh replay.sh`; check the last line and that step 1 reproduces Gu's published enclosure.
2. Read `PROOF.md.diff`: only parameter values and displayed constants change; no step of the argument changes.
3. Read `verify.py.diff`: only the same constants change; each changed line matches a line of `PROOF.md.diff`.

## Contribution note

Devin Wright (NIGHTFALL). AI assisted with the search, certificate preparation, implementation, replay and submission. Devin Wright reviewed and verified the result, references and supporting information. Third-party replay is welcome.
