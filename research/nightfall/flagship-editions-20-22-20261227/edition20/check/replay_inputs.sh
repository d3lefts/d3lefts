#!/usr/bin/env bash
set -eu
set -o pipefail
cd "$(dirname "$0")/.."
E="${EVIDENCE_TO:-$PWD/work/replay}"
mkdir -p "$E"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
unset PYTHONOPTIMIZE
run_one(){
  tag="$1"; shift
  echo "$tag"
  "$@" > "$E/$tag.log" 2>&1 || { tail -25 "$E/$tag.log"; return 1; }
  tail -2 "$E/$tag.log"
}
if [[ "$#" = 0 ]]; then set -- quick; fi
for mode in "$@";do
 case "$mode" in
  quick)
   run_one future sh inputs/NIGHTFALL_Future_Observation_Audit/run.sh
   run_one square bash inputs/NIGHTFALL_19/replay.sh --quick
   run_one basis bash inputs/NIGHTFALL_Observation_Basis/replay.sh quick
   ;;
  finite)
   run_one structural bash inputs/NIGHTFALL_19/replay.sh --finite
   run_one phase bash inputs/NIGHTFALL_3adic_Priority_Audit/run.sh audit
   run_one composition bash inputs/NIGHTFALL_3adic_Composition/replay.sh core
   run_one regenerated sh inputs/NIGHTFALL_Future_Observation_Audit/run.sh full
   ;;
  physics) run_one physics bash inputs/NIGHTFALL_19/replay.sh --physics ;;
  lean)
   run_one basis_lean bash inputs/NIGHTFALL_Observation_Basis/replay.sh lean
   run_one gate_lean bash inputs/NIGHTFALL_3adic_Composition/replay.sh lean
   run_one collection_lean bash inputs/NIGHTFALL_19/replay.sh --kernel
   ;;
  *) echo 'Choose quick, finite, physics or lean';exit 1 ;;
 esac
done
