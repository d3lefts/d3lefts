"""Verify the delivered evidence from its extracted folder. No external services."""
from pathlib import Path
import subprocess,os,sys,zipfile,csv,difflib,json,hashlib
base=Path(__file__).resolve().parent
e=base/'evidence'
if not __debug__: raise SystemExit("Run without -O")
env=dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1',PYTHONOPTIMIZE='0',PYTHONDONTWRITEBYTECODE='1')
if (base/'SHA256SUMS').exists():
    entries=(base/'SHA256SUMS').read_text().splitlines()
    for line in entries:
        digest,filename=line.split('  ',1)
        assert hashlib.sha256((base/filename).read_bytes()).hexdigest()==digest,filename
    print('PASS',len(entries),'file digests',flush=True)
z=next((base/'orig').glob('*.zip'))
assert hashlib.sha256(z.read_bytes()).hexdigest()=='5e1a5c5a0bd8af546182c022bb6638116c77fe56e9f04335b602fc424513375f'
with zipfile.ZipFile(z) as f:
    for old,current in [('counts_independent.log','counts.log'),('independent_full.log','full.log'),('counts_independent.py','counts_independent.py'),('ed20_independent_full.py','ed20_independent_full.py')]:
        names=[k for k in f.namelist() if Path(k).name==old]
        assert len(names)==1 and f.read(names[0])==(e/current).read_bytes()
print("PASS unchanged audit programs and archived logs",flush=True)
for program,log in [('controls','controls'),('cover','cover'),('counts_independent','counts'),('ed20_independent_full','full')]:
    s=subprocess.check_output([sys.executable,str(e/(program+'.py'))],env=env,cwd=e,text=True)
    expected=(e/(log+'.log')).read_text()
    if s!=expected:
        print(''.join(difflib.unified_diff(expected.splitlines(True),s.splitlines(True))))
        raise SystemExit('Log mismatch in '+program)
    print(program,s.splitlines()[-1],flush=True)
    if log=='cover':
        prices=[]
        for line in s.splitlines():
            if line[0].isdigit():
                q,a,b,c,d,f=line.split()
                prices.append([q,str(int(q)-1),a,b,c,a,d,f])
        assert len(prices)==22 and prices==list(csv.reader((base/'curves.csv').read_text().splitlines()))[1:]
assert sum(int(r.split()[6]) for r in (e/'full.log').read_text().splitlines() if 'orientations' in r)==763
qlog=json.loads((base/'search_queries.json').read_text())
assert (len(qlog),sum(len(q['terms']) for q in qlog))==(54,111)
assert len(json.loads((base/'scholarly.json').read_text()))==3
print("PASS all replays and exported cost table. Literature priority requires human assessment.")

