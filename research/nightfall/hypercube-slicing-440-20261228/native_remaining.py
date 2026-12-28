from robust_exact import *
from pathlib import Path
import json, subprocess, gzip, hashlib, os, shutil, concurrent.futures
B=Path('kissat-native')
kissat=B/'build/kissat'; drat=Path('drat-trim/drat-trim')
reps,_,_=classify(5,7)
done={tuple(json.loads(x)[0]) for x in Path('robust_cert_7.jsonl').read_text().splitlines()}
done.add((0,0,3,5,6,9,11))
remain=sorted(set(map(tuple,reps))-done)
def run(c):
 p=B/('case-'+'-'.join(map(str,c)));p.mkdir(exist_ok=True)
 cl,nv,*_=formula(c,7,7)
 inp=p/'input.cnf'; proof=p/'proof.drat'; gz=p/'proof.drat.gz'
 inp.write_bytes(('p cnf %d %d\n'%(nv,len(cl))+''.join(' '.join(map(str,z))+' 0\n' for z in cl)).encode())
 with (p/'solver.log').open('w') as log:
  r=subprocess.run([str(kissat),'--no-binary',str(inp),str(proof)],stdout=log,stderr=subprocess.STDOUT)
 (p/'solver.exit').write_text(str(r.returncode)+'\n');assert r.returncode==20,(c,r.returncode)
 with (p/'checker.log').open('w') as log:
  r=subprocess.run([str(drat),str(inp),str(proof)],stdout=log,stderr=subprocess.STDOUT)
 assert r.returncode==0 and 's VERIFIED' in (p/'checker.log').read_text(),c
 h1=hashlib.file_digest(inp.open('rb'),'sha256').hexdigest();h2=hashlib.file_digest(proof.open('rb'),'sha256').hexdigest()
 (p/'hashes.txt').write_text(h1+'  input.cnf\n'+h2+'  proof.drat\n')
 with proof.open('rb') as f,gzip.open(gz,'wb',compresslevel=5) as g:shutil.copyfileobj(f,g)
 with gzip.open(gz,'rb') as g:assert hashlib.file_digest(g,'sha256').hexdigest()==h2
 # compressed checked copy exists
 proof.unlink()
 (p/'verified.json').write_text(json.dumps({'orientation':c,'variables':nv,'clauses':len(cl),'input_sha256':h1,'proof_sha256':h2,'status':'VERIFIED'}))
 print('VERIFIED',c,flush=True)
 return c
print('scheduled',remain,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,c) for c in remain]):
  print(f.result(),flush=True)
