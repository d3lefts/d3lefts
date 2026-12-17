#!/bin/bash
# How the certificate was found (not needed for verification). Needs scs==3.3.2 (MKL), numpy, scipy, cvxpy, clarabel.
# Run from a copy of Kirschenman's c59-bohr-lower/ directory (MIT) with results/k10_4192-13843from9.json in place.
set -e
R=5202498353/17179869184
python3 src/solve.py 14 $R --lift results/k10_4192-13843from9.json --tail newman --iters 800 --eps 1e-10 --tag a
cp results/k14_5202498353-17179869184a.json results/k14a_chunk1.json
python3 src/solve.py 14 $R --warm --tail newman --iters 800 --eps 1e-10 --tag a
cp results/k14_5202498353-17179869184a.json results/k14a_chunk2.json
# Re-optimize Z0 with P, Q, Z_m fixed (one 120x120 SDP), then round and repair:
python3 ../tools/polish59.py results/k14a_chunk2.json final.json 1e-11 $R
