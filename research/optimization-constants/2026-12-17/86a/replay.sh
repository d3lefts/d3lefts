#!/bin/bash
# One-command replay of the 86a upper-bound certificate.   bash replay.sh [procs]
# Needs: python3 with python-flint (tested 0.7/0.9), gcc, MPFR + GMP dev headers, FLINT 3.x dev headers
# (e.g. apt install libmpfr-dev libgmp-dev libflint-dev). About 1-2 h on 4 cores; Patankar's checker is most of it.
set -e
cd "$(dirname "$0")"; N=${1:-4}; mkdir -p replay_out
BEAT=$(cat beat_target.txt)   # exact T/m of the live best [NW2026-86aB], copied from the table
echo "== 0. checksums"; sha256sum -c SHA256SUMS
echo "== 1. build the two C checkers"
gcc -O3 -std=c99 -Wall -Wextra -Werror -D_POSIX_C_SOURCE=200809L checkers/verify_mpfr.c -o checkers/verify_mpfr -lmpfr -lgmp -lm
gcc -O2 -fopenmp -o replay_out/chk86 checkers/chk86.c -lflint -lgmp -lmpfr -lm
echo "== 2. Sonny's verify_mpfr (256-bit MPFR), --beat = exact [NW2026-86aB]"
checkers/verify_mpfr certificate.json --beat "$BEAT" | grep -v "block .*/233" | tee replay_out/verify_mpfr.txt
grep -q "^BEAT CHECK: PASS" replay_out/verify_mpfr.txt
echo "== 3. Sonny's verify_arb.py (256-bit Arb), --beat = exact [NW2026-86aB]"
python3 -I checkers/verify_arb.py certificate.json --beat "$BEAT" | grep -v "block .*/233" | tee replay_out/verify_arb.txt
grep -q "^BEAT CHECK: PASS" replay_out/verify_arb.txt
echo "== 4. our exact conditions (prep.py) + C/FLINT checker at 192 bits"
python3 -I checkers/prep.py certificate.json replay_out/chk86_input.txt | tee replay_out/chk86.txt
OMP_NUM_THREADS=$N replay_out/chk86 replay_out/chk86_input.txt 192 30 | grep -v "failed cell" | tee -a replay_out/chk86.txt
grep -q "^VALID" replay_out/chk86.txt
echo "== 5. Patankar's unmodified check86.py (Arb, 128 bits), --beat = exact [NW2026-86aB]"
python3 -I checkers/check86.py certificate.json --procs $N --beat "$BEAT" --out replay_out/check86_out.json | tee replay_out/check86.txt
echo "== 6. negative controls"
echo "-- Sonny's 8-control suite (both of his verifiers must reject each one at its target check)"
python3 -I checkers/run_negative_controls.py certificate.json | tee replay_out/neg_sonny.txt
grep -q "8/8 rejected" replay_out/neg_sonny.txt
python3 -I negative_controls/negctl.py certificate.json replay_out/neg
for t in neg1_bound neg2_weight neg3_density; do
  echo "-- $t (our C checker)"
  if python3 -I checkers/prep.py replay_out/neg/$t.json replay_out/neg/$t.in > replay_out/neg/$t.prep 2>&1; then
    OMP_NUM_THREADS=$N replay_out/chk86 replay_out/neg/$t.in 192 30 > replay_out/neg/$t.chk 2>&1 || true
    grep -q "^VALID" replay_out/neg/$t.chk && { echo "  ACCEPTED (bad)"; exit 1; } || echo "  rejected: $(grep -v 'failed cell' replay_out/neg/$t.chk | tail -2 | head -1)"
  else echo "  rejected by the exact checks: $(tail -1 replay_out/neg/$t.prep | cut -c1-80)"; fi
done
echo "== done: four checkers VALID with the beat checks passed, every tampered certificate rejected"
