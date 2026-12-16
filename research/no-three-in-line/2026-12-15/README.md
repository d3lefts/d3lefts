# 98a: polynomial refinement of the final parity-wave patch

Devin Wright (NIGHTFALL), 15 December 2026. [Download the ZIP](NIGHTFALL_98a_late_wave_replay.zip), extract and run `bash replay.sh`. [Fresh default replay log](replay.log) and [exact coefficients](waves.json). This run reused the unchanged five-level tail transcript. Dot (OpenAI) assisted with the fit, checks and packaging. OpenAI ChatGPT assisted with replay and submission. Devin Wright reviewed and verified the claim, references and supporting information.

**Strict proposed lower bound:** `C_98 > 1.5681105967698`.

The exact mass is `12948729704808197407/8257536000000000000`:
an increase of `6730957/66060288000000` (about 1.019 × 10⁻⁷)
over [Kawane's exact mass](https://doi.org/10.5281/zenodo.25248575).
By the inherited sweep reduction this is a lower bound for the
asymptotic constant defined by the liminf over every grid size, not
a construction along a subsequence only.

## What changed

The 96×96 table, its clock, the scale λ, the early/late cutoff, the
final rectangle P, and the two-pass parity order are unchanged.
Only the polynomials a(t), c(t) in P change; the other three parity
classes still use b(t)=(6c(t)−a(t))/5. The whole rectangle P is swept
after all points outside P, so changing its two profiles cannot
affect the earlier-pair integrals for pivots outside P.

The rational coefficient lists in `waves.json` are in ascending
powers of t. A numerical optimization suggested the coefficients, but
replay uses only exact integers and rationals. The bounds 0<a<12/5 and
0<b<4/5, positivity of the available angular budget d(t), and both
cross-term Bernstein inequalities are checked by the two previously
published implementations, on 24 and 48 subintervals respectively.
In particular the bound on every primitive line meeting P is unchanged.
The original mean inside P was 347/400; the new exact mean is
298210957/336000000, about 0.887533.

The mass outside P is unchanged and the area of P is 1/196608, so the
mass difference is exactly the difference of the two means divided
by 196608. The same full-chord enclosure and the same Cauchy–Schwarz
closure therefore apply to the revised patch. The asymptotic
interpretation is inherited from Prellberg's sweep theorem and Gu's
two-pass parity refinement, as cited and explained in Kawane's proof.

## Replay and scope

Run `./replay.sh` with Python 3 and unzip. This verifies the source
bundle hash, runs Kawane's exact baseline checks, replays both exact
Bernstein paths on the new polynomials, rejects a cap mutation, and
compares the exact mass with the old record. The unchanged early
angular transcript and unchanged full-table tail transcript are
inherited from the pinned source; the replay independently checks
the early invariance, primitive line bounds, and patch chord
enclosures using Kawane's baseline checker.

To regenerate the five-level C++ tail transcript on the unchanged
table rather than reusing it, run `./replay.sh --live-tail` (C++20
compiler; optional `THREADS=8`). This can take several minutes.
No new Lean certification or independent outside review is claimed.

Credits: Alswek123 (base table and clock), Thomas Prellberg (sweep
theorem), Alex Gu (parity-wave method), Reid Ryo Kawane (late table,
refined chord enclosure and exact verifiers). The source archive
is unmodified and retained with its notices under CC BY 4.0.
The new polynomial fit, arithmetic checks, and packaging were
AI-assisted.
