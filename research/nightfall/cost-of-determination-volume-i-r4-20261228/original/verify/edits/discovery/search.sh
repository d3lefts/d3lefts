#!/usr/bin/env bash
# Optional reconstruction of proposal matrices and solutions from scratch.
set -eu -o pipefail
cd "$(dirname "$0")"
base=$(cd .. && pwd)
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
mkdir -p "$job/work" "$job/tmp" "$job/pkg/lifts"
cp ./*.py ./*.cpp "$job/work/"
cp SEARCH.sha256 "$job/"
cd "$job/work"
g++ -O3 -std=c++17 fast.cpp -o fast
for w in 4 5 6; do
    python3 -B order.py 5 2 "$w" "../tmp/x$w"
    ./fast < "../tmp/x$w" > "../tmp/r$w"
done
python3 -B extract.py
for name in 0123 00112 00122 01122;do cmp "../pkg/lifts/$name.txt" "$base/lifts/$name.txt";done
echo 'PASS alternating form and three quintics'
if [[ "$*" == small ]];then exit 0;fi
python3 -B try6.py 9 16 fast
tail -1 ../tmp/m6_9_16.log
python3 -B extract.py 6 9 108 16
cmp ../pkg/lifts/111222.txt "$base/lifts/111222.txt"
python3 -B try6.py 6 13 fast
tail -1 ../tmp/m6_6_13.log
python3 -B extract.py 6 6 216 13
cmp ../pkg/lifts/000222.txt "$base/lifts/000222.txt"
cd ..
sha256sum -c SEARCH.sha256
echo 'PASS regenerated certificates and proposal matrix fingerprints'
