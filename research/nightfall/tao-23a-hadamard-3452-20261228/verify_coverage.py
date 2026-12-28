"""Offline verification using classical Paley and Kronecker theorems."""
from pathlib import Path
import json, hashlib, math, subprocess, tempfile, collections
root=Path(__file__).resolve().parent
plan=json.loads((root/'coverage_plan.json').read_text())
receipts={r['order']:r for r in map(json.loads,(root/'full_base_receipts.jsonl').read_text().splitlines())}
orders=[1,2]+list(range(4,3452,4))
assert [r['order'] for r in plan]==orders
known=set(); seen=set(); pairs=0; counts=collections.Counter()
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'replay'
    subprocess.run(['cc','-O3','-march=native','-std=c99',str(root/'replay_hadamard.c'),'-o',str(exe)],check=True)
    for r in plan:
        n=r['order']; m=r['method']; counts[m]+=1
        if m=='trivial': assert n==1
        elif m=='Sylvester': assert n==2
        elif m in ('Paley I','Paley II'):
            p,e,q=r['p'],r['exponent'],r['q']
            assert p>=3 and e>=1 and p**e==q
            assert all(p%d for d in range(2,math.isqrt(p)+1))
            assert (q%4==3 and n==q+1) if m=='Paley I' else (q%4==1 and n==2*(q+1))
        elif m=='Kronecker':
            a,b=r['a'],r['b']; assert a in known and b in known and a*b==n
        elif m=='explicit':
            rec=receipts[n]; f=root/'hadamard'/f'Hadamard_{n:04d}.bits'
            data=f.read_bytes(); assert hashlib.sha256(data).hexdigest()==rec['packed_sha256']
            assert len(data)==n*((n+7)//8)
            expected=n*(n-1)//2
            out=subprocess.check_output([str(exe),str(n),str(f)],text=True).strip()
            assert out==f'VERIFIED {n} {expected} row pairs'
            assert rec['pairs']==expected
            if n in (92,3436):
                bad=Path(tmp)/'mutated.bits'; bad.write_bytes(bytes([data[0]^128])+data[1:])
                assert subprocess.run([str(exe),str(n),str(bad)],capture_output=True).returncode==1
            seen.add(n);pairs+=expected
        else: raise AssertionError(m)
        known.add(n)
assert set(receipts)==seen and len(seen)==188
print('PASS',len(known),'orders;',dict(counts))
print('PASS',pairs,'explicit row pairs; two mutated matrices rejected')
