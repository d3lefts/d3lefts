#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
unzip -oq upper.zip -d upper
unzip -oq lower.zip -d lower
(cd upper && sha256sum -c SHA256SUMS)
python3 final_upper.py
cd lower
sha256sum -c SAMAR_SHA256SUMS
sha256sum -c OVERLAY_SHA256SUMS
target=.38068316600012
python3 verify_overlay.py "$target" overlay.json
python3 verify_direct_secant.py "$target" overlay.json
python3 replay_required_rows.py "$target"
