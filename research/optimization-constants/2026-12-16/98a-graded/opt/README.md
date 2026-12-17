# How patch.json was found (provenance only; not needed for the replay)

`hdir.c` (C, floating point) computes the full chord integral H_p(theta) of the base table at sample points.
`opt2.py` (numpy, cvxpy with the Clarabel solver) picks the 32x32 subcells of cell (90,90) where the scaled
full-chord coefficient is below 1 - margin, orders them by decreasing coefficient, and maximises the total
excess subject to one second-order cone constraint per sample point (3x3 points per subcell, 40,000 directions).
Run used: `cc -O2 -o hdir hdir.c -lm && NS=2 python3 opt2.py 32 40000 1e-5` next to `v96_c98a_record.dat`.
Excesses were then rounded down to integers in units of 1e-5. Nothing in this folder is trusted:
the claim rests only on checkA.py and checkB.py.
