#!/bin/bash
# One-command replay for the 59a lower bound K_2 >= 5202498353/2^34.
# Needs python3 (stdlib only for the two verifiers) and numpy (only to build the congruence
# matrices that Kawane's verifier expects). About 18 minutes on 4 cores, ~4 GB RAM.
set -euo pipefail
cd "$(dirname "$0")"
J=${JOBS:-4}
sha256sum -c SHA256SUMS
cat certificate/k14.xz.part-* > certificate/k14_5202498353-17179869184.json.xz
echo "702cd097c527d54fc633d267128f02ee8a8055667351c79437149a7a0a0aa9b7  certificate/k14_5202498353-17179869184.json.xz" | sha256sum -c -
xz -dkf certificate/k14_5202498353-17179869184.json.xz
C=certificate/k14_5202498353-17179869184.json
echo "== 1. Kirschenman's exact verifier (unmodified, MIT): interval LDL on 2 main + 234 cube LMIs"
python3 -I verifiers/kirschenman/verify_stdlib.py "$C" --jobs "$J"
echo "== 2. Kawane's zero-float verifier (unmodified, Apache-2.0) on the same certificate in its format"
python3 tools/kawfmt.py "$C" certificate/k14_kawane_format.json.gz "$J"
python3 -I verifiers/kawane/verify_c59a_k12.py certificate/k14_kawane_format.json.gz --workers "$J"
echo "== 3. Negative controls: five tampered copies must each be rejected by verifier 1"
python3 tools/negctl59.py "$C" verifiers/kirschenman/verify_stdlib.py "$J"
