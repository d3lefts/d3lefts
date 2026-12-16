"""Additional arithmetic check of the 30a upper certificate, Python 3 + NumPy."""
from fractions import Fraction as Q
import sys,json
import numpy as np
if not __debug__:raise RuntimeError("Enable assertions")
with open(sys.argv[1]) as f:u=json.load(f)['upper_bound']
assert (u['m'],u['s'],u['L'],u['S_G'],u['S_E'])==(7,6,16,10**7,10**12)
x,y,r,M,K,U=[Q(*u[k]) for k in ('x','y','r0','M','K','U_UB')]
assert (x,y,r,M,K,U)==(Q(79,100),Q(883,1000),Q(420150621,10**9),Q(59106542127,10**10),Q(2347761859,10**9),Q(1292543,100000))
assert x*y+(2+x)*r+3*r*r+r**3/y < M*r
assert Q(12925425959101,10**12)**13 < M**12*K**14 < Q(12925425959102,10**12)**13 < U**13
N=65536
S=10**7
for k in ['g0','g1','v1','E']:
 assert len(u[k])==N and all(type(z)==int and z>0 for z in u[k])
g,h,v,e=[np.array(u[k],dtype=np.int64) for k in ('g0','g1','v1','E')]
assert min(g.min(),h.min())>S
# Each destination has two predecessors. Take their maximum by adjacent pairs.
def incoming(z,d):
 assert 0<int(z.min()) and int(z.max())*S+int(d.max())<2**63
 return ((z*S+(d-1))//d).reshape(-1,2).max(axis=1)
t=x**-6
q=y**-6
a,b=t*q,t
D=a.denominator*b.denominator
A,B=int(D*a),int(D*b)
for i in range(N):
 lhs=D*int(g[i])**7*int(e[i//2])+(A if i<N//2 else B)*int(h[i])**7*int(e[N//2+i//2])
 assert lhs*K.denominator**7 <= D*(K.numerator*S)**7*int(e[i])
last={0:np.full(N,S,dtype=np.int64)}
for n in range(1,7):
 cur={}
 for mask in range(1<<n):
  head=mask>>(n-1)
  base=v if n==1 and head else last[mask% (1<<(n-1))]
  z=np.ones(N,dtype=np.int64)
  for it in range(10000):
   assert int(z.max())+int(base.max())<2**63
   p=base+z
   nextz=np.concatenate((incoming(p,g),incoming(z if head else p,h)))
   if np.array_equal(z,nextz):break
   z=nextz
  else:raise RuntimeError("No fixed point")
  cur[mask]=p
 last=cur
# Sum over length-six words using a common denominator for six transitions.
tot=[np.zeros(N,dtype=object) for _ in range(2)]
for mask,p in last.items():
 power=p.astype(object)**7
 for prev in (0,1):
  weight=1; state=prev
  for bit in format(mask,'06b'):
   weight*=D if bit=='0' else (A,B)[state]
   state=int(bit)
  tot[prev]+=power*weight
for i in range(N):
 for j,scale in enumerate((S,int(v[i]))):
  assert tot[j][i]*K.denominator**42<=D**6*scale**7*K.numerator**42
print("PASS: predecessor-pair fixed points with overflow guards, both inner sums, outer inequalities, domino and strict power bracket")
