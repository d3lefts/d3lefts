# 9a: a two-rectangle extension of the 700-coordinate C7 code

Devin Wright (NIGHTFALL), 15 December 2026. [Download the ZIP](NIGHTFALL_9a_C7_lower_replay.zip), extract into a clean directory and run `bash replay.sh --controls`. [Fresh replay](replay.log) with both exact verifiers and seven negative controls. The attribution file describes Kawane’s original contribution. The change here consists of the two additional rows below. Dot (OpenAI) assisted with search, verification and packaging. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed the result and supporting information. Independent review is welcome.

`Θ(C7) > 3.258840747759352572653472940016`, improving on
[Reid Ryo Kawane's listed construction](https://doi.org/10.5281/zenodo.25129482).
The rate gain is about 2.36e-14. It is a strict, small improvement to the
finite construction, not a claim about the exact capacity.

## Certificate change

Retain Kawane's 324 physical factors, the 10-coordinate exchange data, all
previous side rows, and the outer 22,001-rectangle layout. Append the two rows
below to the width-7 side book (35 physical coordinates); the integers are
indices into the existing physical-factor library:

```text
(5, 2, 292, 2, 3, 2, 5)
(5, 3, 309, 5, 6, 2, 3)
```

To find a missing row, fix all but two or three factor slots of a known row.
Intersect the column conflict masks to produce the remaining unresolved
rows. The new factors must separate every row in this intersection,
including the row used to fix the other slots. This search proposes rows;
the proof directly checks all side-row pairs in the enlarged books.

The old and new width-7 pairs (J,Q) are
`(902811994550389567, 320093499704026007)` and
`(902811994581531327, 320093499704026007)`.
Thus J increases by exactly 31,141,760 and Q is unchanged. A side-row
rectangle is a Cartesian product of independent five-coordinate factors.
Two such rectangles are separated if one slot is separated across all its
points. The new rows pass this condition against every original row and
each other. The pinned BPZ/LVfa composition rules, unchanged outer menu,
and recomputed weights give the larger 700-coordinate independent set.
Its exact cardinality is the 360-digit integer in `certificate.json`.
The strict 30-place rate follows by checking
`q^700 < M·10^21000 < (q+1)^700` in integers.

## Replay and attribution

Run `./replay.sh` with a C++17 compiler and Python 3. It checks the exact
two-row difference and the rate comparison, then runs Kawane's unchanged
C++ and Python verifiers. Add `--controls` to run their tamper controls.
No solver or external packages are required. The six upstream artifacts
and all original licensing/attributions are bundled unchanged.
`parent.json` is Kawane's upstream certificate, unmodified and hash-pinned.

Credit for the finite construction refined here goes to Kawane and his
upstream sources, especially Sparks X002, LaVerdi, LVfa, Inan and BPZ.
See the retained `ATTRIBUTION.md` and upstream license notices.
The two additional rows, patch checker, and packaging are AI-assisted.
The included receipts are local exact replays, not outside review or a
new Lean formalization.
