#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 construct.py
python3 family_certificate.py
c++ -O3 -std=c++17 ntt_check.cpp -o ntt_check_rebuilt
./ntt_check_rebuilt heights_u70.txt modular_rebuilt.txt
cmp modular_table.txt modular_rebuilt.txt
python3 independent_replay.py
sha256sum -c SHA256SUMS.txt
