from itertools import combinations
from math import comb
from fractions import Fraction as F
def bits(N,k):
 return [sum(1<<i for i in X) for X in combinations(range(N),k)]
def passes(U,E,q):
 return all((U&e).bit_count()>=q for e in E)
def price(N,E,q):
 for k in range(N+1):
  if any(passes(U,E,q) for U in bits(N,k)):return k
 return None
cases=0;critical=0;highproofs=0
for N in range(6,13):
 for h in range(2,min(6,N//2)+1):
  K=N//2
  if K+h>N:continue
  for s in range(1,h):
   e=h-s;C=(1<<s)-1;M=list(range(s,s+K+e));U0=C+sum(1<<i for i in M)
   Fsmall=[C+sum(1<<i for i in P) for P in combinations(M,e)]
   D=[((1<<N)-1)^U for U in bits(N,K) if U&C]
   rows=Fsmall+D
   assert len(set(rows))==len(rows) and all(x.bit_count()>=h for x in rows)
   assert price(N,rows,1)==K+1
   assert price(N,rows,h)==K+h
   assert len(D)==comb(N,K)-comb(N-s,K)
   # Every D row is individually indispensable at q=1: its complement
   # passes all small rows and every OTHER dense row; intersection with own zero.
   for r in D:
    U=((1<<N)-1)^r
    assert U.bit_count()==K and passes(U,Fsmall,1)
    assert all((U&R)!=0 for R in D if R!=r)
    critical+=1
   # Partition M into e-sets, padding the final group with elements from M.
   proof=[]
   for i in range(0,len(M),e):
    p=M[i:i+e];p+= [v for v in M if v not in p][:e-len(p)]
    proof.append(C+sum(1<<v for v in p))
   assert len(proof)==(len(M)+e-1)//e and set(proof)<=set(Fsmall)
   assert price(N,proof,h)==K+h and passes(U0,rows,h)
   highproofs+=1;cases+=1
print('PASS',cases,'finite catalogues, exact C1 and Ch; dense critical-row witnesses',critical,'high-price proof constructions',highproofs)
# Suspension identity for exact price AND optimum-preserving subfamilies:
# exhaust all small families of nonempty rows through 3 labels and demands
# assuming all rows meet high demand; q=1..min row size.
ncheck=0
for N in range(1,4):
 for mask in range(1,1<<(2**N-1)):
  E=[i for i in range(1,2**N) if (mask>>(i-1))&1]
  for d in range(1,min(e.bit_count() for e in E)+1):
   old=price(N,E,d)
   for qshift in range(1,3):
    core=((1<<qshift)-1)<<N
    assert price(N+qshift,[e|core for e in E],d+qshift)==old+qshift
    ncheck+=1
print('PASS',ncheck,'finite suspension-price identities; applies to each subfamily')
print('h | maximizing core sizes s | exact leading coefficient')
for h in range(2,21):
 values={s:2*(h-s)*(1-F(1,2**s)) for s in range(1,h)}
 m=max(values.values())
 opt=[s for s in values if values[s]==m]
 print(h,opt,m)
