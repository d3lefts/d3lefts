#!/bin/sh
# One-command replay. Usage: sh replay.sh [workers]   (Python 3.10+, standard library only)
set -e
W=${1:-4}
cd "$(dirname "$0")"
echo "== inputs"; sha256sum -c SHA256SUMS
echo "== checker A (full)";  python3 -I -B checkA.py v96_c98a_record.dat patch.json "$W"
echo "== checker B (full)";  python3 -I -B checkB.py v96_c98a_record.dat patch.json "$W"
echo "== negative controls (each must FAIL)"
neg() { if "$@" > /tmp/neg98a.log 2>&1; then echo "CONTROL DID NOT FAIL: $*"; exit 1; else echo "rejected as expected: $* -> $(grep -E 'FAIL|Error|error' /tmp/neg98a.log | tail -1)"; fi; }
for c in A B; do
  neg env ONLY=118 python3 -I -B check$c.py v96_c98a_record.dat control_raise_118.json 1
  neg env ONLY=117 python3 -I -B check$c.py v96_c98a_record.dat control_double_117.json 1
  neg env ONLY=144 python3 -I -B check$c.py v96_c98a_record.dat control_swap_last_two.json 1
done
python3 -I -c "import sys;d=open('v96_c98a_record.dat','rb').read().split();d[1+90*96+90]=b'6066';open('/tmp/tampered98a.dat','wb').write(b' '.join(d)+b'\n')"
for c in A B; do neg env ONLY=0 python3 -I -B check$c.py /tmp/tampered98a.dat patch.json 1; done
echo "== all checks passed and all controls rejected"
