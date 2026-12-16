#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.txt
PYTHON=${PYTHON:-python3}
"$PYTHON" exact_moments.py
beat=304915878106842549628407996845/168884986026393934524567257088
"$PYTHON" -u verify_arb.py certificate.json --beat "$beat"
${CC:-cc} -std=c99 -O3 -D_POSIX_C_SOURCE=200809L verify_mpfr.c -o verify_mpfr -lmpfr -lgmp -lm
./verify_mpfr certificate.json --beat "$beat"
