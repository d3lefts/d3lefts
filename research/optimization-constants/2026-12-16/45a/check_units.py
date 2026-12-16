"""Recompute every projected mod-4 unit using literal union bitsets, using no float arithmetic after decoding."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm,prod,isqrt
from pathlib import Path
import re
def order(q):
 assert q>2 and all(q%d for d in range(2,isqrt(q)+1))
 return next(k for k in range(1,q) if pow(2,k,q)==1)
def regenerate(qs,ds):
 D=lcm(*ds); g=gcd(D,4)
 ones=(1<<D)-1
 c_mask=[(ones//((1<<g)-1))<<r for r in range(g)]
 d_mask=[ones//((1<<d)-1) for d in ds]
 N=len(qs); M=g*prod(qs)
 out=Counter({D:g*prod(q-d for q,d in zip(qs,ds))})
 for choose in range(1,1<<N):
  take=[i for i in range(N) if (choose>>i)&1]
  w=ds[take[0]]*prod(qs[j]-ds[j] for j in range(N) if j not in take)
  for diffs in product(*(range(ds[i]) for i in take[1:])):
   hit=d_mask[take[0]]
   for i,d in zip(take[1:],diffs):hit|=d_mask[i]<<d
   for mask in c_mask:
    out[D-g*(hit&mask).bit_count()]+=w
 assert sum(out.values())==M
 return {F(t,D):F(w,M) for t,w in out.items() if w}
def quant(s,D):
 x=F(s); a=round(x*D)
 assert abs(x-F(a,D))<F(1,4*D) and float(F(a,D))==float(s)
 return F(a,D)
def main():
 path=Path('certs/c45-51-profile/vec_400.txt')
 it=iter(path.read_text().splitlines())
 n=int(next(it));assert n==400
 for _ in range(n):
  ct,name=next(it).split();qs=list(map(int,re.findall(r'\d+',name))); ds=list(map(order,qs))
  M=lcm(*ds);Q=prod(qs); v=Counter()
  for j in range(int(ct)):
   w,x,*rest=next(it).split()
   v[quant(x,M)]+=quant(w,4*Q)
  assert regenerate(qs,ds)==v,name
 print('All 400 vector projections match literal residue unions exactly.')
if __name__=='__main__':main()
