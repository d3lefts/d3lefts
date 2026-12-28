from robust_exact import *
from pysat.card import CardEnc, EncType
import subprocess, tempfile, gzip, hashlib, pathlib, os
BASE=pathlib.Path(__file__).resolve().parent
CHECKER=os.environ.get("DRAT_TRIM","drat-trim")

def test(args):
    c,n,miss=args
    clauses,nvars,E,rows=formula(c,n,miss); nxt=nvars+1
    dest=BASE/('robust_cert_'+str(miss));stem='-'.join(map(str,c))
    if os.environ.get('VERIFY_ONLY')=='1':
        sat=False;model=[];proof=gzip.decompress((dest/(stem+'.drat.gz')).read_bytes()).decode().splitlines()
    else:
        with Solver(name='cadical195',bootstrap_with=clauses,with_proof=True) as solver:
            sat=solver.solve();model=solver.get_model() if sat else []
            proof=solver.get_proof() if not sat else None
    if not sat:
        dimacs=('p cnf %d %d\n'%(nxt-1,len(clauses))+''.join(' '.join(map(str,z))+' 0\n' for z in clauses)).encode()
        cert=('\n'.join(proof)+'\n').encode()
        with tempfile.TemporaryDirectory(dir='/tmp') as temp:
            f=pathlib.Path(temp);(f/'input.cnf').write_bytes(dimacs);(f/'proof.drat').write_bytes(cert)
            r=subprocess.run([CHECKER,str(f/'input.cnf'),str(f/'proof.drat')],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200)
            assert r.returncode==0 and b's VERIFIED' in r.stdout,(c,r.returncode,r.stdout[-2000:])
        hashes=hashlib.sha256(dimacs).hexdigest()+'  input.cnf\n'+hashlib.sha256(cert).hexdigest()+'  proof.drat\n'
        if os.environ.get('VERIFY_ONLY')=='1':
            assert (dest/(stem+'.sha256')).read_text()==hashes
        else:
            dest.mkdir(exist_ok=True);(dest/(stem+'.drat.gz')).write_bytes(gzip.compress(cert,mtime=0))
            (dest/(stem+'.sha256')).write_text(hashes)
    marked=[e for e,d in E.items() if sat and model[d-1]>0]
    return c,sat,marked,len(clauses)

if __name__=='__main__':
    import sys
    miss=int(sys.argv[1]); reps,_,_=classify(5,7);t=time.time()
    dest=BASE/('robust_cert_'+str(miss))
    outpath=BASE/('robust_cert_'+str(miss)+'.jsonl')
    results=[json.loads(line) for line in outpath.read_text().splitlines()] if outpath.exists() else []
    done={tuple(x[0]) for x in results}
    previous=BASE/('robust_exact_'+str(miss)+'.jsonl')
    solverdone={tuple(json.loads(line)[0]) for line in previous.read_text().splitlines()} if previous.exists() else set()
    rem=[c for c in reps if tuple(c) not in done]
    rem.sort(key=lambda c:tuple(c) in solverdone)
    print('initial',len(results),'remaining',len(rem),flush=True)
    with outpath.open('a') as out,Pool(int(os.environ.get('WORKERS','5'))) as p:
        for r in p.imap_unordered(test,((c,7,miss) for c in rem),chunksize=1):
            results.append(r);out.write(json.dumps(r)+'\n');out.flush()
            print('checked',len(results),'sat',sum(x[1] for x in results),'elapsed',time.time()-t,flush=True)
    print('final',len(results),'sat',sum(x[1] for x in results),'clauses',sum(x[3] for x in results),flush=True)
