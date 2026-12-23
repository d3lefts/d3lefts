Download [NIGHTFALL_13b_replay.zip](NIGHTFALL_13b_replay.zip) and extract it before replay. SHA-256 `d09c94fb00ba8e3aaf493d3a5bb4d2a5ae68b30a6b59f35592ebb97622e33764`.

# Tao 13b (Lebesgue universal covering constant): upper bound C_13b < 0.84408315331

## Claim

There is a compact convex planar set Omega that contains a congruent copy of every planar set of
diameter at most 1, with

    0.84408315330640364 < |Omega| < 0.84408315331,

so **C_13b < 0.84408315331** (convention of the 13b page: infimal area of a convex universal cover for
diameter-1 sets; translations, rotations and reflections allowed, as in [Gu2026]).

The previous table entry [NW2026-13b] from PR #937 gives 0.844085539018*. This update improves it by 0.000002385708. The comparisons in the proof diffs are against Gu’s original construction.

## What changed (new) and what is inherited

Inherited unchanged: Gu's entire construction and proof (`upstream/gu/PROOF.md`): the hexagon cover with two
slanted cuts, six unit arcs, the chord RU at the top, the algebraic curve Gamma, the angle-selection lemma and the
chord lemma. Gu's checker `verify.py` is inherited line for line apart from constants.

New: Gu fixed four free parameters by hand: a = 19/150, b0 = 13/400, c0 = 1287/10000 and the selection angle
delta = 2 arctan(27/500). The proof is valid for any values satisfying the strict inequalities it displays. We
optimised area over all four subject to every inequality in Gu's checker staying positive, and froze

    a              = 126252479/10^9
    b0             = 33859859/10^9
    c0             = 126725321/10^9
    tan(delta/2)   = 16809843/250000000      (params.json)

The chord RU moves lower and further right, which the chord lemma allows once delta is retuned with it. At the
optimum three conditions bind: the chord-lemma margins m0 and m2 (now about 1e-9, were 1.9e-5 and 2.3e-4) and
convexity at the corner R (det(T-Q, nu(R,U)) about 1e-9). Two further SLSQP runs from randomly perturbed feasible
starts converged to the same point (area to about 3e-16), so this looks like the optimum of Gu's four-parameter family;
a larger gain needs a structural change to the top of the cover.

`PROOF.md` is Gu's proof with only the parameters and the displayed constants that depend on them replaced
(`PROOF.md.diff`). `verify.py` is Gu's checker with the same constants replaced
(`verify.py.diff`). Every displayed constant enters the argument only through the strict inequality it states.
Constants of Gu's that still hold with the new parameters (0.35, 0.03, 0.515, 0.018, 0.0002, 0.00024) are kept and
still checked.

## How to replay (one command)

    sh replay.sh

Python 3.8+ standard library only, under one second. It (0) checks SHA-256 of the pinned upstream files, (1) runs
Gu's unchanged checker on Gu's parameters, (2) runs `verify.py` (main check), (3) runs the second check, (4) runs nine
negative controls. Output of our run is in `receipt_replay.txt`.

## What checked it

1. Main check: `verify.py` = Gu's checker (outward-rounded integer interval arithmetic at 1e-55, degree-24 Taylor
   models with remainder for Gamma), all checks pass, area in [0.84408315330640364536, 0.84408315330640364537].
2. Second check: R. R. Kawane's independent clean-room replay of Gu's proof (`upstream/kawane`, written from PROOF.md
   without Gu's code; two outward-rounded engines, decimal 1e60 and binary 2^200), with its hard-coded Gu-specific
   thresholds replaced by the sign conditions the proof uses (`second_check/kawane_param.py.diff`, 17 lines) and run on
   `params.json`. Both engines pass and agree to 20 digits on the area.
3. Negative controls (`negative_controls.py`), all refused: area claim tightened below the enclosure; c0 + 1e-6;
   tan(delta/2) + 1e-5; b0 - 1e-6; Gu's parameters with the new claim; the same four tampers on the second check
   (refused by the chord lemma m0/m2 and the area test).

These computational checks do not establish external review.

## Files

- `params.json` - the witness (four exact rationals and the claim)
- `PROOF.md`, `PROOF.md.diff` - the proof for these parameters, and its diff against Gu's
- `verify.py`, `verify.py.diff` - main checker, and its diff against Gu's
- `second_check/` - Kawane-based second checker, patched copy and diff
- `negative_controls.py`, `replay.sh`, `receipt_replay.txt`
- `upstream/gu/` - Gu's verify.py, PROOF.md, LICENSE (MIT), from FireflySentinel/optimization-constants-llm-experiment
  @ c9a9682a9bdf9cbc73a839953d35ef35eee84a81, lebesgue-universal-cover/ (unchanged at that repo's HEAD on 16 Dec)
- `upstream/kawane/` - replay_c13b_lebesgue.py, LICENSE (Apache-2.0), from mrsoarer-rgb/optimization-constants-replays
  @ 06cf8e137608086f6bec1314662759cbb8b6d1f5, c13b-gu2026/
- `upstream/SHA256SUMS` - checksums of the pinned files
- `tools/` - the search harness (parameterised sign-only copy of Gu's checker, margin collector, SLSQP driver). Not
  needed for the replay. Needs numpy and scipy.

## Licences and credit

Construction, proof and checker: Alex Gu [Gu2026], MIT licence (notice in `upstream/gu/LICENSE`, applies to
`verify.py` and `PROOF.md` here as derivatives). Second checker: Reid Ryo Kawane [Kaw2026-13b], Apache-2.0
(`upstream/kawane/LICENSE`; `second_check/kawane_param.py` is a modified copy, changes listed in its diff). Earlier
geometry of the slanted cuts and arcs: Gibbs [Gib2018], Sprague, Pál.

## How to verify

1. Run `sh replay.sh`; check the last line and that step 1 reproduces Gu's published enclosure.
2. Read `PROOF.md.diff`: only parameter values and displayed constants change; no step of the argument changes.
3. Read `verify.py.diff`: only the same constants change; each changed line matches a line of `PROOF.md.diff`.
4. Optional: confirm in Gu's PROOF.md that each changed constant is used only through its sign (sections 2, 3.1,
   3.2, 4.3, 6), e.g. m0, m1, m2 > 0 suffice for g_K(delta) > 0 in the chord lemma.

## Submission

Devin Wright (NIGHTFALL), 16 December 2026. Duet (Claude, Anthropic) assisted with parameter search, proof revisions and interval checks. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed and verified the claims, references and supporting information.
