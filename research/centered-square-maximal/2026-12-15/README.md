# 47a: strict lower bound 1.7072190420678

Devin Wright (NIGHTFALL), 15 December 2026. [Download the archive](NIGHTFALL_47a_lower_replay.zip), extract into a fresh directory and run `bash replay.sh`. [Fresh replay log](replay.log) and [exact summary](summary.json). Dot (OpenAI) assisted with search, implementation and verification. OpenAI ChatGPT assisted with replay and submission. Devin Wright reviewed and verified the claim, references and supporting information.

For the [centered square Hardy–Littlewood maximal constant in dimension two](https://teorth.github.io/optimizationproblems/constants/47a.html),
`C_47 > 1.7072190420678`. Relative to [Reid Ryo Kawane's listed construction](https://doi.org/10.5281/zenodo.25139858) the improvement is more than
`0.0000432505975`. We use the same 4,682 atoms, masses and periods.
There are 23,265 distinct original boxes (the prior certificate listed 23,275
witness rectangles) and 4,035 new boxes, for 27,300 witnesses.

## Construction and proof

Work at threshold one. If a rational box `[a,b] × [c,d]` has periodic atom
mass `m`, choose the largest multiple `r` of `1/(2·10^14)` with
`4r² < m`. The clipped rectangle of centers
`[b-r,a+r] × [d-r,c+r]` lies in the strict maximal superlevel set:
the square of radius `r` at each of its centers covers the full box.
We refresh the radii and rectangles of the distinct original boxes by
this rule. To find new boxes, we probe points outside the current union:
a grid of centers, offsets from witness edges, and points in the
uncovered slabs of a rectangle sweep. Sorting nearby atoms by
L-infinity distance supplies nested candidate boxes. Search is not part
of the proof: the added integer boxes are frozen in `added_boxes.txt`;
the verifier recomputes all masses without using search data.

The exact rectangle union divided by period mass is
`45136706130254362674952859007/26438731655420000000000000000`
(`1.7072190420678230783…`). Its area and coverage are checked in both
sweep directions. The exact finite ratio, not just its periodic limit,
is checked against the claimed decimal.

For the finite reduction, retain an `N × N` block of periods with
`N=10^16` and take centers only in its inner `(N-4)²` cells.
The 2-cell boundary margin is wider than every witness radius, so all
periodic atoms used by those centers are present. Smear each atom into a
uniform square of radius `ε=10^-30` about the atom. The box mass still
lies inside the enlarged centered square of radius `r+ε`. The checker
shows `4(2Rmax+1)ε < min(m-4r²)`, so this enlarged square retains average
strictly above one. Thus the finite integrable density proves
`C_47 ≥ (A/M)(N-4)²/N² > 1.7072190420678`. This is the
finite truncation/smearing argument used by Kawane, after Tomar and Lin.

## Replay and provenance

Run `./replay.sh` with Python 3, a C compiler supporting 128-bit integers,
curl, unzip and sha256sum. Or give the absolute path to Kawane's original
Zenodo ZIP as the sole argument. The script pins the ZIP and base JSON by
SHA-256. It reconstructs the full certificate, checks all box masses with
a 2D offline Fenwick sweep, checks rectangle area in both directions with
a segment tree, and checks the finite inequality using exact rationals.
It then checks the same certificate with Kawane's unchanged Python and C99
verifiers. The overclaimed finite target 1.70722 is rejected.

Credit for the starting measure and original witness data goes to Kawane,
building on Lin, Tomar, Pinho, Weill, Röhrig, Feng and Sparks, as documented
in the Zenodo source and Tao's table. The coverage search, new verification
and packaging were AI-assisted. No outside replay, Lean proof of this new
bound, or prior upstream submission in the original archive is claimed.
