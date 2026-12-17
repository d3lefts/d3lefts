# 98a (no-three-in-line, lower bound): a graded final patch, C98 > 1.5681119977*

## Claim and gain
C98 = liminf F(n)/n >= M = 115613761369791803/73728000000000000 = 1.568111997745657... > 1.5681119977.

* Over the 16 December table value, Prellberg's [Pre2026c] (#967, merged 16 Dec 2026;
  1849819204062653201/1179648000000000000 = 1.56811116...): gain 108650446183/131072000000000000 = 8.29e-7.
* Over our earlier [NW2026-98a] (12948729704808197407/8257536000000000000): gain 1.40e-6.

This changes the witness, not just its last digits: [Pre2026c] finishes with one rectangle at height 1;
here the end of the sweep is a graded patch of 145 subcells whose heights are chosen by convex
optimisation and certified one by one. `NOTE.md` has the construction and the argument.

## Witness
* `v96_c98a_record.dat`: Kawane's 96x96 height table and clock [Kaw2026-98a] (heights sum 1445165795, scale 1e-5),
  unchanged. SHA-256 f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c.
* `patch.json`: the 145 subcells (a, b) of the 32x32 split of cell (90,90), in visiting order, with integer excesses
  in units of 1e-5 (sum 5291163, largest 274646). Everything else is scaled by lambda = 1.00000073 as in [Pre2026c].

## Replay
`sh replay.sh 4` (Python 3.10+, standard library only; 4 = worker processes). It checks SHA256SUMS, then runs:
* `checkA.py` (with `enclose.py`, `loads.py`): exact rationals (Python Fraction and int). About 15 minutes on 4 cores.
* `checkB.py`: written separately and shares no code with A; integer coordinates and Decimal at 40 digits
  rounded upwards. About 30 minutes on 4 cores.

Each checker recomputes, from the table and patch alone: the mass M; line loads for all primitive directions
of height <= 4 exactly, with a tail bound above that (A <= 1.99980 < 2); the inherited exterior coefficient
3 lambda^2 K/pi0^2 < 1 - 1e-8 from the published angular maxima; and, for every patch subcell, an upper bound on
the earlier-pair coefficient using Gu's convex-majorant enclosure [Gu2026, §5] on boxes of side 2/(96*256),
quartered where needed. Worst bound over all subcells: A 0.9999984267, B 0.9999984267, both < 1 - 1e-8.
The full replay (both checkers and all controls) took 48 minutes on 4 cores; its log is `logs/replay.log`.

Negative controls, run by the same script, each must be rejected by both checkers:
subcell 118's excess raised by 25%; subcell 117's excess doubled; the last two subcells visited in swapped order;
and the table with h[90][90] changed by one unit (rejected by the pinned hash).

## New vs inherited
New: the graded 145-subcell patch (positions, order, excesses), the per-subcell certification, both checkers,
the line-load recomputation and the controls. Inherited and not re-run: Kawane's table and clock; the six
Alswek123 [Als2026] and five Kawane [Kaw2026-98a] angular maxima for the sweep before the patch; Theorem 2 of
[Pre2026a]; Gu's polygonal reduction and convex enclosure [Gu2026]; Prellberg's idea [Pre2026c] of moving the final
region to the very end with raised height. During preparation Claude replayed Prellberg's checker
(`check.py 8`), which reproduced his `replay.txt` exactly; his code is not included here (no licence file).
How the patch was found is in `opt/` (not part of the proof).

## Licence and credit
`v96_c98a_record.dat` is from Reid Ryo Kawane's archive (doi:10.5281/zenodo.25248575), CC BY 4.0; it is unchanged.
Credit to Kawane, Alswek123, Alex Gu and Thomas Prellberg as listed above. New files here are offered under the
MIT licence.

## Status
Found and checked by Claude (Anthropic) for Devin Wright (NIGHTFALL). Checked by the two exact checkers above;
no independent human replay or Lean proof is claimed, so the asterisk stays. Devin Wright personally reviewed this result and supporting information. OpenAI ChatGPT assisted with submission checks and preparation.
