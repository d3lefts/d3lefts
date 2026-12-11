# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
from itertools import combinations,product
from collections import Counter
R=[int(s,2) for s in ['0000000001110110001001','0011100001101110100011','1000010000111101101011','0110000000010011111111','0110000000001111100111','0001110000000000011111','0000001111111111111111']]
def rank(xs):
 b={}
 for x in xs:
  while x:
   p=x.bit_length()-1
   if p in b:x^=b[p]
   else:b[p]=x;break
 return len(b)
def xor(xs):
 a=0
 for x in xs:a^=x
 return a
C=[xor(R[i] for i in range(7) if x>>i&1) for x in range(128)]
cols=[sum(((R[i]>>j)&1)<<i for i in range(7)) for j in range(22)]
assert rank(R)==7 and min(x.bit_count() for x in C if x)==5
print('code rank, weights',rank(R),Counter(x.bit_count() for x in C))
for k in [3,4]:
 ds=[sum(1<<i for i in S) for w in range(1,k+1) for S in combinations(range(22),w) if not xor(cols[i] for i in S)]
 assert rank(ds)=={3:9,4:15}[k]
 print('dual generation',k,rank(ds))
# Minimum weight of outside support to reach each logical character: 0/1 subset DP.
eta=[]
for c in C:
 d=[99]*128;d[0]=0
 for j,a in enumerate(cols):
  w=0 if c>>j&1 else 1
  d=[min(d[z],d[z^a]+w) for z in range(128)]
 eta.append(c.bit_count()+max(d))
assert [rank(g for g in range(1,128) if eta[g]<=k) for k in range(4,11)]==[0,0,2,4,6,6,7]
assert all(g<64 for g in range(128) if eta[g]<=9)
assert eta[0]<=8
print('fully visible ranks',[(k,rank(g for g in range(1,128) if eta[g]<=k)) for k in range(4,11)])
P=[]
for g in range(64,128):
 if C[g].bit_count()<=9:
  vs=[v for v in range(1,128) if not C[g]&C[v]]
  assert len(vs)==1 and vs[0]<64 and C[g].bit_count()==9
  P.append((g,vs[0]))
assert P==[(65,1),(68,3),(72,32),(81,60),(93,27),(98,46),(126,43)]
print('pairs',P)
# symmetric-form functionals
F=[sum((((g>>i&1)*(v>>j&1)^((g>>j&1)*(v>>i&1) if i!=j else 0)))<<k for k,(i,j) in enumerate((i,j) for i in range(7) for j in range(i,7))) for g,v in P]
assert rank(F)==6 and xor(F)==0
print('symmetric constraint rank, xor',rank(F),xor(F))
def f(x):
 a,b,c,d,e,f,g=[x>>i&1 for i in range(7)]
 return (b*f*(d^g))^(b*(a^d)*(a^e))^(c*f*(a^e^f))^(a*g)^(c*f)^(f*g)
assert all(f(x)^f(x^g)^f(x^v)^f(x^g^v)==1 for g,v in P for x in range(128))
# direct expectation via visible character set, 7*64 logical, 7*512 physical
for g,v in P:
 for u in range(128):
  if (u&v).bit_count()%2==0:
   assert sum((-1)**(f(x)^f(x^g)^((u&x).bit_count()%2)) for x in range(128))==0
print('derivatives and logical Pauli expectations verified')
mons=list(combinations(range(7),3)); masks=[sum(1<<i for i in t) for t in mons]
def sig(fun):
 s=0;p=0
 for j,(g,v) in enumerate(P):
  def D(x):return fun(x)^fun(x^g)^fun(x^v)^fun(x^g^v)
  z=D(0);p^=z
  for i in range(7):s|=(D(1<<i)^z)<<(7*j+i)
 return s|(p<<49)
ss=[sig(lambda x,m=m:int(x&m==m)) for m in masks]
assert rank(ss)==29
print('sigma rank and nullity',rank(ss),35-rank(ss))
# enumerate all rank-3 RREF bases in F2^7, direct evaluation of their products
S=set();count=0
for piv in combinations(range(7),3):
 slots=[(i,j) for i in range(3) for j in range(piv[i]+1,7) if j not in piv]
 for bits in range(1<<len(slots)):
  rows=[1<<p for p in piv]
  for k,(i,j) in enumerate(slots):
   if bits>>k&1: rows[i]|=1<<j
  count+=1
  a,b,c=rows
  S.add(sig(lambda x:((x&a).bit_count()&1)*((x&b).bit_count()&1)*((x&c).bit_count()&1)))
assert count==11811
target=1<<49
print('3-subspaces, distinct signatures, target single/pair',count,len(S),target in S,any(s^target in S for s in S))
assert sig(f)==target and target not in S and not any(s^target in S for s in S)
