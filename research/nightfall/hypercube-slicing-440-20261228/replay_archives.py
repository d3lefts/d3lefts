#!/usr/bin/env python3
"""Replay Q7 proof archives one case at a time with bounded disk usage.
Run with all original zip files in --archives. --hash-only validates proof
bytes, NOT the logical proof. Without it every object is replayed by DRAT-trim.
"""
import argparse,gzip,hashlib,json,subprocess,tempfile,zipfile,shutil
from pathlib import Path
from robust_exact import formula,classify

def hashfile(f):return hashlib.file_digest(f,'sha256').hexdigest()
def load_json(z,n):return json.loads(z.read(n))
def process_archive(z,receipt,checker,hash_only):
    if 'BATCH_MANIFEST.json' in z.namelist():
        m=load_json(z,'BATCH_MANIFEST.json')
        for r in m['records']:
            c=r[0];assert r[1] is False and r[3]==69762
            stem='robust_cert_7/'+'-'.join(map(str,c))
            yield c,stem+'.drat.gz',stem+'.sha256',m['files'][stem+'.drat.gz'],m['files'][stem+'.sha256']
    else:
        m=load_json(z,'MANIFEST.json')
        records=m.get('records',[m])
        for r in records:
            c=r['orientation'];assert r['variables']==32812 and r['clauses']==69762
            prefix=('case-'+'-'.join(map(str,c))+'/') if 'records' in m else ''
            yield c,prefix+'proof.drat.gz',prefix+'hashes.txt',r['files']['proof.drat.gz'],r['files']['hashes.txt']

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--archives',type=Path,required=True)
    p.add_argument('--drat-trim',type=Path,default=Path('drat-trim'))
    p.add_argument('--hash-only',action='store_true')
    p.add_argument('--allow-partial',action='store_true',help='Permit an incomplete archive set for smoke tests only.')
    p.add_argument('--receipt-dir',type=Path,default=Path('receipts'))
    p.add_argument('--scratch',type=Path,default=None)
    args=p.parse_args()
    reps,_,_=classify(5,7);want=set(map(tuple,reps));covered=set()
    for rfile in sorted(args.receipt_dir.glob('*.receipt.json')):
        r=json.loads(rfile.read_text())
        name=rfile.name.removesuffix('.receipt.json')+'.zip'
        if name=='native_lastcase.zip':name='Q7_native_lastcase.zip'
        f=args.archives/name
        if args.allow_partial and not f.exists():continue
        assert f.stat().st_size==r['bytes']
        with f.open('rb') as h:assert hashfile(h)==r['archive_sha256'],name
        local=set()
        with zipfile.ZipFile(f) as z:
            for c,gzname,hname,gh,hh in process_archive(z,r,args.drat_trim,args.hash_only):
                c=tuple(c);assert c in want and c not in covered
                nh=z.read(hname);assert hashlib.sha256(nh).hexdigest()==hh
                expected=nh.decode().splitlines()
                cl,nv,*_=formula(c,7,7)
                assert len(cl)==69762 and nv==32812
                cnf=('p cnf %d %d\n'%(nv,len(cl))+''.join(' '.join(map(str,v))+' 0\n' for v in cl)).encode()
                assert hashlib.sha256(cnf).hexdigest()==expected[0].split()[0]
                with tempfile.TemporaryDirectory(dir=args.scratch) as d:
                    d=Path(d)
                    with z.open(gzname) as g:assert hashfile(g)==gh
                    with z.open(gzname) as g,gzip.GzipFile(fileobj=g) as proof,(d/'proof.drat').open('wb') as dst:shutil.copyfileobj(proof,dst)
                    with (d/'proof.drat').open('rb') as h:assert hashfile(h)==expected[1].split()[0]
                    if not args.hash_only:
                        (d/'input.cnf').write_bytes(cnf)
                        result=subprocess.run([str(args.drat_trim.resolve()),str(d/'input.cnf'),str(d/'proof.drat')],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                        assert result.returncode==0 and b's VERIFIED' in result.stdout,(c,result.stdout[-4000:])
                covered.add(c);local.add(c)
                print('HASH PASS' if args.hash_only else 'DRAT VERIFIED',c,flush=True)
        assert local=={tuple(c) for c in r.get('orientations',[r.get('orientation')])}
    print('COVERAGE',len(covered),'/',len(want),'MISSING',sorted(want-covered),flush=True)
    if not args.allow_partial:assert covered==want
    if args.hash_only:print('HASH-ONLY MODE: NOT A PROOF REPLAY')
    elif covered==want:print('ALL PROOF OBJECTS VERIFIED; COMPLETE ORIENTATION COVERAGE')
if __name__=='__main__':main()
