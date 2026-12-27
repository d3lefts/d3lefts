"""Compare all executable finite checks with the archived outputs. No network."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import subprocess
import hashlib
import sys
import os
import difflib

root = Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise SystemExit('Enable Python assertions. Remove -O and unset PYTHONOPTIMIZE.')
if sys.version_info < (3,11):
    raise SystemExit('Use Python 3.11 or later.')

def verify(manifest):
    file = root / manifest
    count=0
    for line in file.read_text().splitlines():
        digest, name = line.split('  ',1)
        data = (file.parent / name).read_bytes()
        if hashlib.sha256(data).hexdigest()!=digest:
            raise ValueError('Digest mismatch in '+manifest+' for '+name)
        count+=1
    print('PASS',manifest,count,'files',flush=True)

def run(job):
    folder,script,expected = job
    with TemporaryDirectory() as temp:
        csv = Path(temp)/'witnesses.csv'
        args = [sys.executable,'-I','-B',script]
        if script.endswith('.cjs'):
            args=['node',script]
        if script=='partition_check.py':
            args+=['--csv',str(csv)]
        p = subprocess.run(args, cwd=root/folder, stdout=subprocess.PIPE, check=True)
        if script=='partition_check.py' and csv.read_bytes()!=(root/'ar/witnesses.csv').read_bytes():
            raise ValueError('Regenerated witness CSV differs.')
        actual = p.stdout.decode().replace('\r\n','\n')
        wanted = (root / expected).read_text()
        if script=='checks/run_all.py':
            if not actual.startswith("Python "):
                raise ValueError("Missing Python version header")
            actual=actual.split('\n',1)[1]
            wanted=wanted.split('\n',1)[1]
        if actual!=wanted:
            diff=difflib.unified_diff(wanted.splitlines(True),actual.splitlines(True))
            raise ValueError(script+' output mismatch\n'+''.join(diff)[:1400])
        return 'PASS '+folder+'/'+script+' matches '+expected

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--quantum']):
        raise SystemExit('usage: python3 -B replay.py [--quantum]')
    for manifest in ['SHA256SUMS.txt','opt/SHA256SUMS','ar/SHA256SUMS',
                     'ar/certification/SHA256SUMS','qu/SHA256SUMS.txt','review/SHA256SUMS.txt']:
        verify(manifest)
    jobs = [('qu','replay.py','qu/expected.txt'),('review','review_replay.py','expected/review.txt')]
    jobs.extend(('tests',s+'.py','expected/'+s+'.txt')
                for s in ('upper','lower','structure','uniform','triangle','bridge'))
    if len(sys.argv)==1:
        jobs = [('opt','checks/run_all.py','opt/notes/replay.txt')]+jobs+[
            ('opt','checks/check_figure.cjs','opt/notes/figure-replay.txt'),
            ('ar','checks.py','ar/checks.log'),
            ('ar','partition_check.py','ar/partition.log'),
            ('ar','singleton_control.py','ar/singleton_control.log'),
            ('tests','exact_pattern.py','expected/exact_pattern.txt')]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(run,jobs):
            print(result,flush=True)
    print('PASS',len(jobs),'replay groups. Lean is outside this finite replay.')
