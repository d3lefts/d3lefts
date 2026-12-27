#!/usr/bin/env bash
# From an extracted package. Outputs go to work/ so that the shipped files remain intact.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 restore.py
mkdir -p work/replay
if test "$#" -eq 0; then set -- core; fi
for mode in "$@";do
 case "$mode" in
  core)
    for proc in verify negative stability computational;do
      key="$proc"
      if [[ "$proc" == verify ]]; then key=price; fi
      if [[ "$proc" == computational ]]; then key=direct; fi
      python3 "check/$proc.py" | tee "work/replay/$key.log"
      diff -u "evidence/$key.log" "work/replay/$key.log"
    done
    python3 check/table.py work/tables
    for f in purchases.csv separating_sets.csv;do cmp evidence/$f work/tables/$f;done ;;
  second)
    python3 check/second.py | tee work/replay/second.log
    diff -u evidence/second.log work/replay/second.log ;;
  price-lean)
    lean check/Price.lean | tee work/replay/price_lean.log
    diff -u evidence/price_lean.log work/replay/price_lean.log ;;
  quick|finite|physics|lean)
    bash check/replay_inputs.sh "$mode" ;;
  build|lab)
    # Use a separate tree, even when the user rebuilds with different tool versions.
    stage="$(mktemp -d "$PWD/work/rebuild-XXXXXXXX")"
    mkdir -p "$stage/evidence"
    cp -R paper lab check assemble.py "$stage"
    ln -s "$PWD/inputs" "$stage/inputs"
    if test "$mode" = build;then
      (cd "$stage/paper"; for pass in 1 2; do pdflatex -interaction=nonstopmode -halt-on-error Main.tex > build.log;done
       if grep -E 'Overfull|undefined references|referenced but does not exist' build.log;then exit 1;fi)
      (cd "$stage"; python3 assemble.py |tee evidence/assembly.log)
      diff -u evidence/assembly.log "$stage/evidence/assembly.log"
    else
      (cd "$stage"; python3 check/lab.py; python3 check/test_lab.py)
      cmp lab/NIGHTFALL_Observation_Lab_20.html "$stage/lab/NIGHTFALL_Observation_Lab_20.html"
    fi
    echo "Rebuilt outputs are in $stage" ;;
  *)echo "Choose core, second, price-lean, build, lab, quick, finite, physics or lean";exit 2 ;;
 esac
done
