#!/bin/sh
set -eu
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
python3 replay.py
python3 upstream/verify_exact_dod_s28_s5.py
