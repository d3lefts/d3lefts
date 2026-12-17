#!/usr/bin/env bash
# One-command replay for the 81a upper bound C_81a < 2.076091*.  About 3 minutes.
# Needs: bash, git, patch, sha256sum, python3 (>= 3.9) with numpy, python-flint (tested 0.9.0), mpmath (tested 1.4.1).
set -euo pipefail
cd "$(dirname "$0")"
R=receipts/replay; mkdir -p "$R"
echo "== 1. checksums";  sha256sum -c SHA256SUMS
echo "== 2. fetch [Tir2026-81a] verifier at the pinned commit"
W=$(mktemp -d)
git clone -q https://github.com/theslyprofessor/brun-constant-c81a "$W/tir"
git -C "$W/tir" checkout -q 1b6f0f07abbb79be06efccc7b9998ebf692cf0e9
echo "ac8967ade687408729ace7f36489634a6b86fba47aaad4dd7c5bb1e0b5686ea8  $W/tir/verify_c81a.py" | sha256sum -c -
mkdir -p "$W/orig" "$W/new"
cp "$W/tir/verify_c81a.py" "$W/orig/"; cp "$W/tir/verify_c81a.py" "$W/new/"
echo "== 3. inherited: [Tir2026-81a] as published"
(cd "$W/orig" && python3 -I -W error verify_c81a.py) | tee "$R/tir_original.json" | grep -E '"status"|upper_bound_10d'
grep -q '"upper_bound_10d": "2.0762963712"' "$R/tir_original.json"
echo "== 4. patched verifier (Lemma (1') constants, new parameters, 7 negative controls)"
patch -s -d "$W/new" -p1 < verifier/c81a-lemma1prime.patch
echo "c272e25d119eef7161d039e94a52b82c18f7e95657c71250bcf7849949f67873  $W/new/verify_c81a.py" | sha256sum -c -
(cd "$W/new" && python3 -I -W error verify_c81a.py) | tee "$R/verify_c81a_patched.json" | grep -E '"status"|upper_bound_10d|negative_controls_refused'
grep -q '"status": "CERTIFIED_PASS"' "$R/verify_c81a_patched.json"
grep -q '"negative_controls_refused": 7' "$R/verify_c81a_patched.json"
echo "== 5. Lemma (1'), checker 1 (Arb, 256 cells/octave)"
python3 -I lemma/lemma81.py 256 1000000 1000000 19/100 179/1000 | tee "$R/lemma81.txt" | tail -4
echo "== 6. Lemma (1'), checker 2 (mpmath intervals + fsum, 240 cells/octave, own c1/c2, identity c = c1*c2)"
python3 -I lemma/lemma81_check.py 240 1000000 1000000 19/100 179/1000 | tee "$R/lemma81_check.txt" | tail -4
echo "== 7. second evaluation of the bound (mpmath intervals, Gu's script structure)"
python3 -I check/upper_iv.py 479/2000 567/1000 9/40 179/1000 19/100 12000 6000 2076091/1000000 | tee "$R/upper_iv.txt" | tail -2
echo "== 8. negative controls (each must FAIL)"
neg() { if "$@" > "$W/neg.out" 2>&1; then echo "NOT REFUSED: $*"; exit 1; else echo "refused: $*"; tail -1 "$W/neg.out"; fi; }
{
neg python3 -I lemma/lemma81.py 256 1000000 1000000 185/1000 175/1000
neg env LEMMA_NC=c1 python3 lemma/lemma81_check.py 64 10000 10000 1 1
neg python3 -I check/upper_iv.py 479/2000 567/1000 9/40 179/1000 19/100 12000 6000 2076090/1000000
neg python3 -I check/upper_iv.py 24/100 57/100 25/100 91/100 91/100 12000 6000 2076091/1000000
neg python3 -I check/upper_iv.py 23/100 567/1000 9/40 179/1000 19/100 12000 6000 2076091/1000000
} | tee "$R/negative_controls.txt"
rm -rf "$W"
echo "ALL CHECKS PASSED: C_81a < 2.076091 (certified 2.0760905432)"
