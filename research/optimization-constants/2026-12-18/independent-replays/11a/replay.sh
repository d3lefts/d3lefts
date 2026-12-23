#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
base=${1:?give a new, empty checkout destination}
test ! -e "$base"
mkdir -p "$base"
cd "$base"
git init -q
git fetch --depth=1 https://github.com/tejasvi/hamming-cube-poincare 3acfd50db9c0bde9f3f80f08f254236f07416782
git checkout --detach FETCH_HEAD
git apply --check "$here/imports-only.patch"
git apply "$here/imports-only.patch"
python3 -I -B "$here/verify_source.py" "$PWD"
cd lean/sharp
lean --version
mapfile -t roots < <(grep -rh '^import Mathlib\.' Poincare11a Poincare11b | awk '{print $2}' | sort -u)
lake exe cache get "${roots[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c55e6e786f49471c72fbddbec5415808896aec1e
lake build Poincare11b
lake env lean Axioms.lean
lake env lean "$here/TaoStatement.lean"
