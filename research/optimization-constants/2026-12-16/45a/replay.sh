#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.txt
python3 test_mod8.py
python3 check_units.py
python3 event.py
python3 prep_gap.py
gzip -dc certs/c45-51-profile/atoms_rest400_17.txt.gz > atoms.txt
${CXX:-g++} -O3 -std=c++20 gap.cpp -lgmpxx -lgmp -o gap
./gap atoms.txt > gap2.out
cmp expected.txt gap2.out
python3 independent.py
python3 result.py
