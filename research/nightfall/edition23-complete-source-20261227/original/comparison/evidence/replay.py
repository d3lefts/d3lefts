"""Run from any directory with Python >=3.10 and the archive unpacked."""
from pathlib import Path
import hashlib, sys, subprocess
root=Path(__file__).resolve().parent
entries=(root/'SHA256SUMS').read_text().splitlines()
for line in entries:
    digest,rel=line.split('  ',1)
    if hashlib.sha256((root/rel).read_bytes()).hexdigest()!=digest:
        raise SystemExit('Manifest mismatch in '+rel)
print('PASS manifest',len(entries),'files')
for stem in ['profiles','calibration','reverse','tier']:
    p=subprocess.run([sys.executable,'-I',str(root/'checks'/(stem+'.py'))],check=True,
                     capture_output=True,text=True)
    if p.stdout!=(root/'logs'/(stem+'.log')).read_text():
        raise SystemExit('Unexpected output for '+stem)
    print(p.stdout,end='')
print('PASS four audit replays. These are finite checks only.')
