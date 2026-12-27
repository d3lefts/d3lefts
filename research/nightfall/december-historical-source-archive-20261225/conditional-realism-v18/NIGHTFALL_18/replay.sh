#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
unset GRID PYTHONOPTIMIZE
sha256sum --check --quiet SHA256SUMS
echo 'PASS source manifest'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if (( $# == 0 )); then set -- --core; fi
for step in "$@"; do
  case "$step" in
    --core)
      for f in shear_modes unified limitstate one_generator check_positivity_continuity check_algebraic_continuum; do
        python3 "checks/$f.py"
      done
      cp -R checks/curvature "$work/curvature"
      (cd "$work/curvature"
       for f in check_v01 check_repo check_v2 check_corner independent_check check_extensions check_v7; do
         python3 "$f.py"
       done)
      python3 checks/diagonals.py
      python3 checks/pbw.py
      python3 checks/positive.py
      python3 checks/graph_margin.py
      python3 review/third/NIGHTFALL_causal_non_dust_clock_audit.py
      python3 review/third/check_clock_orbit_quantization.py
      python3 checks/audit.py
      for f in pairs conditioning local_example direct_flow material_sector check_robust_clock_pairs check_quantum_clock_exact NIGHTFALL_material_clock_audit curves NIGHTFALL_quantum_clock_quotient_audit quantum_edges; do
        python3 "checks/$f.py"
      done
      ;;
    --full)
      python3 checks/NIGHTFALL_quantum_clock_order_measurement_audit.py
      mkdir -p "$work/full"
      cp -R verify review "$work/full/"
      (
        cd "$work/full"
        for f in exact_checks bianchi grid_test; do python3 "review/$f.py"; done
        python3 review/check_edges.py verify/classical.py
        cd verify
        for f in orders clocks laws structure sector information classical quantum spacetime; do
          python3 "$f.py" | tee "$work/$f.summary"
        done
        python3 - "$work" <<'PY'
from pathlib import Path
import sys,re
results=[]
for p in Path(sys.argv[1]).glob('*.summary'):
    r=re.search(r'^'+p.stem+r'\.py: (\d+) passed, 0 failed',p.read_text(),re.M)
    if not r: raise SystemExit('No success line for '+p.stem)
    results.append(int(r[1]))
assert len(results)==9 and sum(results)==249,results
print('PASS 249 default checks in nine programs')
PY
      )
      ;;
    --fine)
      mkdir -p "$work/fine"
      cp -R verify "$work/fine/"
      (cd "$work/fine/verify" && GRID=24 python3 spacetime.py --fine)
      ;;
    --lean) bash lean/check.sh ;;
    --lean-direct) bash lean/check.sh --direct ;;
    --figures)
      mkdir -p "$work/draw"
      cp -R figures verify "$work/draw/"
      (cd "$work/draw" && python3 figures/make_figures.py)
      echo 'PASS figure script in temporary tree'
      ;;
    --pdf)
      mkdir -p build
      cp -R tex figures *.tex "$work/"
      for f in Conditional_Realism_18 Sharp_Time_Compatibility; do
        (cd "$work"
          for i in 1 2 3; do
            pdflatex -interaction=nonstopmode -halt-on-error "$f.tex" > "$f.build" || { tail -n 24 "$f.build"; exit 1; }
          done
          if grep -E 'Overfull|undefined references|multiply defined|Citation .*undefined' "$f.log"; then exit 1; fi
        )
        cp "$work/$f.pdf" build/
        if cmp -s "build/$f.pdf" "$f.pdf"; then
          echo "PASS byte-identical $f.pdf"
        else
          echo "Built build/$f.pdf with differing bytes. Check TeX, fonts and engine versions."
        fi
      done
      ;;
    *) echo 'Usage: bash replay.sh [--core] [--full] [--fine] [--lean] [--lean-direct] [--figures] [--pdf]' >&2; exit 2 ;;
  esac
done
