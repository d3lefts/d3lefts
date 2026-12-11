# Extracted verbatim from research/nightfall/2026-12-09-branch-magic/manuscript/verify_all.py (commit 1579c20).
"""Integer replay of both strict-gap seeds, using subset syndrome costs."""
from itertools import combinations

def rank(xs):
 b={}
 for x in xs:
  while x:
   p=x.bit_length()-1
   if p in b:x^=b[p]
   else:b[p]=x;break
 return len(b)
def xor(xs):
 r=0
 for x in xs:r^=x
 return r

def check(rows,k,h,pairs,beta,twist=None):
 R=list(map(lambda s:int(s,2),rows));r=len(R);n=len(rows[0]);M=1<<r
 C=[xor(R[i] for i in range(r) if g>>i&1) for g in range(M)]
 cols=[sum(((R[i]>>j)&1)<<i for i in range(r)) for j in range(n)]
 assert rank(R)==r
 def dual_rank(k):return rank(sum(1<<i for i in S) for w in range(1,k+1) for S in combinations(range(n),w) if not xor(cols[i] for i in S))
 assert dual_rank(3)<n-r==dual_rank(4)
 D=[]
 for g,c in enumerate(C):
  d=[n+1]*M;d[0]=0
  for j,a in enumerate(cols):
   w=0 if c>>j&1 else 1
   d=[min(d[z],d[z^a]+w) for z in range(M)]
  D.append([x+c.bit_count() for x in d])
 eta=list(map(max,D)); H=[g for g in range(1,M) if eta[g]<=k]
 assert eta[0]<=k and rank(H)==r-1 and all(not (g&h) for g in H)
 assert rank(g for g in range(1,M) if eta[g]<=k+1)==r
 cross=[g for g in range(M) if g&h]
 assert all(C[g]&C[v] for g in cross if C[g].bit_count()<=k for v in cross)
 sums=set();vs=[]
 for g,v in pairs:
  assert g&h and not v&h and not C[g]&C[v]
  # A window of size k covering supp g, whose complement kernel is exactly {0,v}
  found=False
  for S in combinations(range(n),k):
   mask=sum(1<<j for j in S)
   if C[g]&~mask:continue
   if [a for a in range(M) if not C[a]&mask]==[0,v]: found=True;break
  assert found
  sums.add(g^v);vs.append(v)
 assert len(sums)==1 and xor(vs)==0
 th=twist if twist is not None else h
 gs=[g for g in range(M) if g&th]
 assert min(D[g][beta(g)] for g in gs)>=k
 if twist is not None:assert min(D[g][beta(g)^th] for g in gs)>=k
 print(n,r,'dual rank',dual_rank(3),dual_rank(4),'quotient rank',rank(H),'h_eta',k+1,'PASS')
# Map the printed physical words to logical masks independently.
def pairs_from_words(rows,words):
 R=[int(s,2) for s in rows]; lookup={xor(R[i] for i in range(len(R)) if x>>i&1):x for x in range(1<<len(R))}
 return [(lookup[int(g,2)],lookup[int(v,2)]) for g,v in words]
R9=['001100101','010101110','100011101','000100001','101101001']
P9=pairs_from_words(R9,[('011001011','000110000'),('011101010','000010001'),('011011010','000100001')])
check(R9,5,2,P9,lambda g:((g&1)<<1)|((g&2)>>1))
R7=['0000110','0001010','0110000','1010010','0000001']
P7=pairs_from_words(R7,[('1010010','0001100'),('1010100','0001010'),('1011000','0000110')])
check(R7,4,8,P7,lambda g:((4|16) if g&1 else 0)^(((g>>2)^(g>>4))&1),twist=1)
