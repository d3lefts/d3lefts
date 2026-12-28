"""Constructive certificate for every admissible n<3452.
Paley I, Paley II, Sylvester H2, and Kronecker product are classical theorems.
Choose explicit matrix witnesses only when these three closure rules cannot
produce an order from smaller certified orders. Independently validate all
base pixels and row distances; no reliance on the Explorer's UNKNOWN list.
"""
import json,hashlib,subprocess,concurrent.futures
from pathlib import Path
from replay_hadamard import get
limit=3452

def prime_power(q):
 p=2
 while p*p<=q and q%p:p+=1
 if p*p>q:return q,1
 z=q;k=0
 while z%p==0:z//=p;k+=1
 return (p,k) if z==1 else None

def plan():
 known={1:{'order':1,'method':'trivial'},2:{'order':2,'method':'Sylvester'}};paley={}
 for q in range(3,limit):
  x=prime_power(q)
  if not x:continue
  if q%4==3:n=q+1;mode='Paley I'
  elif q%4==1:n=2*(q+1);mode='Paley II'
  else:continue
  if n<limit:paley[n]={'order':n,'method':mode,'q':q,'p':x[0],'exponent':x[1]}
 for n in range(4,limit,4):
  if n in paley:known[n]=paley[n];continue
  pair=next(((a,n//a) for a in sorted(known) if 1<a<n and n%a==0 and n//a in known),None)
  if pair:known[n]={'order':n,'method':'Kronecker','a':pair[0],'b':pair[1]}
  else:known[n]={'order':n,'method':'explicit'}
 assert set(known)=={1,2,*range(4,limit,4)}
 return known

def verify_base(n):
 r=get(n);p=Path('hadamard')/f'Hadamard_{n:04d}.bits';out=subprocess.check_output(['./replay_hadamard',str(n),str(p)],text=True).strip();assert out==f'VERIFIED {n} {n*(n-1)//2} row pairs';r['c_replay']=out;return r
if __name__=='__main__':
 known=plan();Path('coverage_plan.json').write_text(json.dumps(list(known.values()),indent=2));todo=[n for n,r in known.items() if r['method']=='explicit'];print('total admissible',len(known),'explicit bases',len(todo),flush=True)
 import collections
 print('methods',collections.Counter(r['method'] for r in known.values()),flush=True)
 with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex,Path('full_base_receipts.jsonl').open('w',buffering=1) as f:
  for i,r in enumerate(ex.map(verify_base,todo),1):f.write(json.dumps(r)+'\n');print(i,r['order'],r['pairs'],flush=True)
 print('ALL BASES VERIFIED',flush=True)
