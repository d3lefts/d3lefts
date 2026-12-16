#!/bin/sh
set -eu
cd "$(dirname "$0")"
cat base.zip.part* > base.zip
sha256sum -c SHA256SUMS
unzip -oq base.zip -d base
unzip -oq overlay.zip -d overlay
python3 base/rebuild.py "$@"
cd overlay
python3 apply_patch.py ../base/construction.json.gz --json
cc -O3 score.c -lgmp -o score
./score dot231.u64 7012352 > gmp.log
cmp gmp.log try42.log
cat gmp.log
gzip -dc construction_dot231.json.gz > final.json
cc -O3 ../base/check_ntt.c -o ntt
./ntt final.json > ntt.log
cat ntt.log
python3 - <<'PY'
from fractions import Fraction
from pathlib import Path
import re
s=Path("ntt.log").read_text().strip()
m=re.fullmatch(r"checkerB N=7012352 argmax_k=-1116174 ties=1 digits=(\d+),(\d+),(\d+) direct_hi=0 direct=(\d+),(\d+)",s)
a,b,c,h,l=map(int,m.groups())
t=108335997260103009388467743579042406793
if not (a+4611686018326724609*(b+4611686018058289153*c)==(h<<64)+l==t):raise ValueError("NTT discrepancy")
v=Fraction(2*t,7012352*2**106)
if not Fraction("0.380854886788635230")<v<Fraction("0.380854886788635231"):raise ValueError("rounding")
print("PASS",v)
PY
