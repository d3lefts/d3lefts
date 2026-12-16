# 57c: a tighter radius certificate for the same five-arc domain

Devin Wright (NIGHTFALL), 15 December 2026. [Download the archive](NIGHTFALL_57c_upper_replay.zip), extract and run `bash replay.sh`. [Replay log](replay.log) and [candidate](candidate.json). Dot (OpenAI) assisted with the tighter cover, checks and packaging. OpenAI ChatGPT assisted with replay and submission. Devin Wright reviewed and verified the claim, references and supporting information.

**Proposed strict upper bound: `C_57c < 0.65626800389`.**
The current [Tao table](https://teorth.github.io/optimizationproblems/constants/57c.html)
displays 0.6562680045. The gain over that displayed bound is 6.1e-10.
This is a verification refinement, **not** a new slit geometry:
the exact radius R and the five rational polynomial arcs are unchanged
from [Gupta's domain](https://github.com/mnn31/bloch-57c/tree/c13db8494d1f931d83b3d579ddd547f5b7e48d00).

For the fixed domain D, the new upper bound for the inradius is
25000000001/25000000000 = 1 + 4e-11, versus 1 + 5e-10 in that submission.
With the independent Arb capacity check the certified lower bound for the
conformal radius is greater than 1.52376772007942. The two certified
quantities give the stated strict ratio by outward-rounded arithmetic.

## Verification

* `cap_fast.py` uses Gupta's unchanged `my_check.py` exact Bernstein
  tests for pairwise arc disjointness and its Arb verification of
  Wikström's logarithmic-capacity integral and variation terms. It
  raises the Arb series cap to 64 and checks the final ratio strictly
  against the rational target.
* `fast_cover.py` covers a full symmetry sector by dyadic squares.
  A square is outside the sector, covered via the outer circle, or
  certified by four Arb corner inequalities using one exterior arc
  point or a single Goodman radial slit. Distance to that slit
  segment is convex. The arc points are lifts of exact rational
  parameter values; only promising points are evaluated in Arb.
  The floating-point grid and KD tree merely propose witness
  indices and do not certify any distance. Failed proof attempts
  subdivide the box or reject the input.

Under Wikström's analytic lemmas, $r(D,0)^3=R^6/(\Delta_R\operatorname{cap}T)$,
and the ratio of the inradius to the conformal radius of D gives an
upper bound for 57c by normalizing a Riemann map at the origin.
The analytic reduction is inherited, not newly attributed here.

Run `./replay.sh` with Python 3, python-flint 0.9.0, NumPy and SciPy.
The unchanged input and code are retained with their original notices.
Credits: Frank Wikström (domain family, capacity reduction, and original
verifier); Manan Gupta (specific fixed domain and independent Arb
capacity implementation). The tighter cover and packaging were
AI-assisted. No new Lean proof or outside replay is claimed.
