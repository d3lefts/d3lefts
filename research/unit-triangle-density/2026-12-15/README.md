# 100a: five-inequality spectral refinement

Devin Wright (NIGHTFALL), 15 December 2026. [Download the archive](NIGHTFALL_100a_upper_replay.zip), extract into a fresh directory and run `bash replay.sh`. [Fresh replay log](replay.log). Dot (OpenAI) assisted with search, implementation and verification. OpenAI ChatGPT assisted with replay and submission. Devin Wright reviewed and verified the claim, references and supporting information.

**Proposed bound:** `C_100a ≤ 546537737493 / 10^12 = 0.546537737493`
for the upper Banach density of a measurable planar set avoiding unit
equilateral triangles. The previous listed upper bound was
`0.546540641`; the improvement is exactly `0.000002903507`.

The three probes and all 329 congruence transfer tables are unchanged
as exact JSON data to Sonny's [pinned certificate](https://github.com/SonnyChecksIn/unit-triangle-density-100a/tree/f6fcf2da04493caa564b45b05d9116cc574c9f7a).
Their exact maxima are unchanged. A linear program working with the spectral
floor relative to the value at zero replaced the 16 auxiliary inequalities
by five: three alternating eleven-point arithmetic-progression
hypermetrics and two seven-point concentric-triangle hypermetrics.
No optimizer output is trusted by the verifier.

## Proof and integers

Average the three probe inequalities over planar isometries. Congruent
transfer terms cancel in this average. Adding the five auxiliary
inequalities gives `K d + Σ W_r F(r) ≤ B`, where `F` is the radialized
two-point correlation. The inequalities follow by applying
`S(S-1) ≥ 0` to the integer signed sum of binary occupancy indicators.
Their validity and all probe maxima, distances, and cancellation
coefficients are checked in the pinned verifier.

For a periodic set of density `d`, Fourier expansion gives the
nonnegative spectrum of its two-point correlation. The zero frequency
has mass `d²`, and the remaining mass is `d-d²` by Parseval.
Radial averaging turns its Fourier factors into `J_0(rt)`. Thus with
`H(t)=Σ W_r J_0(rt)`, `G=H(0)` and `H(t)≥A`, one gets
`ΣW_r F(r) ≥ Gd²+A(d-d²)`. Truncating a general set to a square
and periodically repeating that square with a gap greater than one
preserves triangle avoidance and approaches its upper Banach density.

The certified integers are
`K = 98797532476`, `G = -6434563698`, `A = -6434564715`,
`B = 50479847732`. Hence
`1017 d² + 92362967761 d ≤ 50479847732`.
The coefficients are positive; the displayed upper bound is on the
strictly larger side of the positive root by exact integer arithmetic.

## Replay

Install Python 3 dependencies `numpy`, `python-flint` and `mpmath`.
Run `./replay.sh`. It checks the patch scope, runs the exact combinatorial checks
in Sonny's unchanged verifier, and runs a distinct Arb spectral
enclosure. Run `./replay.sh --full` to add Sonny's two spectral
routines and adversarial controls.
The latter uses `|H''|≤(1/2)Σ|W_r|r²`, by the integral formula for
`J_0`, so the lower endpoint value on each secant interval of length
`h`, minus `h² sup|H''|/8`, bounds the whole interval. It covers
`[0,2048]` and uses the analytic Bessel tail after 2048.
A deliberately overclaimed spectral floor must be rejected.

The original README, licenses and attributions are retained under
`upstream/`. The revised optimization, proof notes and checks are
AI-assisted. No outside replay, Lean proof of this refinement, or
submission is claimed.
