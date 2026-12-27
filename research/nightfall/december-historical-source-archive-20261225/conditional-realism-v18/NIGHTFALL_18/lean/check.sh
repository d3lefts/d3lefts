#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [[ "$#" = 1 && "$1" = --direct ]]; then
  test -n "$LEAN_PATH"
  runner=(lean)
elif [[ "$#" = 0 ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
  if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    lake exe cache get
  fi
  runner=(lake env lean)
else
  exit 2
fi
"${runner[@]}" --version | tee "$out/version"
grep -Fq 'version 4.36.0,' "$out/version"
for f in 'SpatialWave:spatialwave' 'Unification:unification' 'LocalContinuity:localcontinuity' 'Continuum:continuum' 'ClockPairs:clockpairs' 'ConditionalRealism:legacy'; do
  "${runner[@]}" "${f%:*}.lean" >"$out/${f#*:}.log" 2>&1 || { cat "$out/${f#*:}.log"; exit 1; }
done
python3 ../checks/audit.py "$out"
