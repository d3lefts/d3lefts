#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python checker_exact.py
python checker_adversarial.py
