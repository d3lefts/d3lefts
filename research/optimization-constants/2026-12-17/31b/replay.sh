#!/usr/bin/env bash
# One-command replay of C_31b <= 0.677442958697 (see README.md for the exact claim).
# Usage: ./replay.sh [path/to/s2r_7_7_z1617_witness.u32]   (omit to regenerate the witness, ~50 min on 4 cores)
# Needs: git, g++ (C++17), python3, python-flint (pip install python-flint), ~8 GB RAM, ~40 GB free disk.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; WIT="${1:-}"
SONNY=https://github.com/SonnyChecksIn/chvatal-sankoff-upper-bound-31b
PIN=462628e227dba4c6afdfe2eb8bdda51f5884a21a
rm -rf "$HERE/work"; git clone -q "$SONNY" "$HERE/work"; cd "$HERE/work"; git checkout -q "$PIN"
sha256sum -c "$HERE/pinned/upstream_SHA256SUMS"
git apply "$HERE/patch/solver_mutex.patch"         # only change: add the missing #include <mutex>
mkdir -p bin
g++ -O3 -march=native -std=c++17 -pthread src/solver_s2red.cpp -o bin/solver_s2red
g++ -O3 -march=native -std=c++17 -pthread verify/verifier_exact.cpp -o bin/verifier_exact
./bin/solver_s2red 6 6 39 250 certs/s2r_6_6 4 > solve_6_6.log      # regenerates Sonny's (6,6) calibration witness
if [ -n "$WIT" ]; then
  cp "$HERE/certs/s2r_7_7_cert.json" certs/s2r_7_7_cert.json; cp "$WIT" certs/s2r_7_7_witness.u32
else
  ./bin/solver_s2red 7 7 1617 10000 certs/s2r_7_7 4 10 30 | tee solve_7_7.log
  cmp certs/s2r_7_7_cert.json "$HERE/certs/s2r_7_7_cert.json" >/dev/null 2>&1 || echo "note: regenerated cert differs in run-dependent fields (timing/RSS or lambda bracket); the verifier below decides"
fi
sha256sum certs/s2r_7_7_witness.u32
PLH=$(python3 -c "import json;print(json.load(open('certs/s2r_7_7_cert.json'))['P_L_hi'])")
PLL=$(python3 -c "import json;print(json.load(open('certs/s2r_7_7_cert.json'))['P_L_lo'])")
python3 verify.py                                  # Sonny's unchanged stdlib verifier: C++ exact check of all 4.09e9 transitions, 100,000-pair LCS audit, his 8 controls, exact Fraction log bound
python3 -I "$HERE/tools/logbound_arb.py" 1617 10000 "$PLH" 10000000000 677442958697 1000000000000
"$HERE/tools/negative_controls.sh" "$PWD/bin/verifier_exact" "$PWD/certs/s2r_7_7_witness.u32" "$PLH" "$PLL"
echo "REPLAY COMPLETE"
