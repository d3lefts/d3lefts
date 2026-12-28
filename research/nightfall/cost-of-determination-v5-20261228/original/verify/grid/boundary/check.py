"""Read and compare the two table streams. Test disjoint traces again by vertex deletion."""
from sys import argv
from collections import Counter
from functools import cache
from itertools import product,combinations
from pathlib import Path
from math import comb
if not __debug__: raise RuntimeError("Run with assertions")
def load(p):
    v=[]
    for row in open(p):
        *t,b=map(int,row.split())
        assert t==sorted(set(t))
        v.append((-b,tuple(t)))
    assert len(set(v))==len(v)
    return sorted(v)
rows=load(argv[1]);assert rows==load(argv[2])
sizes=Counter(i for i,row in rows)
assert sizes=={9:182,11:2762,12:13476},sizes
print("Matching table sets by anchor orbit:",dict(sorted(sizes.items())),"total",len(rows))
F=list(product(range(3),repeat=5))
ALL=[{v for v,w in enumerate(F) if (w[i],w[j])==ab}
     for i,j in combinations(range(5),2) for ab in product(range(3),repeat=2)]
S=[]
for l in Path(__file__).with_name('d2.in').read_text().splitlines():
    m,*v=map(int,l.split());S.append(set(v[:m]))
plain=[[c for c in ALL if not c&s] for s in S]
def independent_pack(row,b,n):
    incident=[set() for _ in row];pos={v:1<<i for i,v in enumerate(row)}
    pool=set(row)
    for c in b:
        t=pool&c
        assert len(t)>=2
        h=sum(pos[v] for v in t)
        for j in t:incident[pos[j].bit_length()-1].add(h)
    @cache
    def ok(mask,k):
        if k==0:return True
        if mask.bit_count()<2*k:return False
        v=mask&-mask
        if any(c&mask==c and ok(mask^c,k-1) for c in incident[v.bit_length()-1]):return True
        return ok(mask^v,k)
    return ok((1<<len(row))-1,n)
for i,row in rows:
    s=S[i-1]
    assert not s.intersection(row) and len(row)+len(s)==17
    assert all(0<=w<243 for w in row)
    assert independent_pack(row,plain[i-1],10-len(s))
print("Disjoint traces verified by vertex recursion:",len(rows))
# Rebuild all physical one-grid incidences from the nine site indices.
P=set(product(range(3),repeat=2))
C=Counter()
for word in range(512):
    missing=[divmod(i,3) for i in range(9) if word>>i&1]
    if not any(a[j]==b[j] for a,b in combinations(missing,2) for j in (0,1)):continue
    R=frozenset((x,y) for x,y in P if all(x==a or y==b for a,b in missing))
    C[R]+=1
assert C.pop(frozenset())==328
assert all(C[frozenset([v])]==14 for v in P)
assert all(C[frozenset(v for v in P if v[k]==a)]==4 for a in range(3) for k in (0,1))
assert len(C)==15
print("Physical incidence from 512 subsets: 14 point copies, 4 per line, 328 empty")
b=[comb(5,i)*8**(5-i)*14**i for i in range(6)]
L=sum(b[:2]);B=b[2];P0=sum(b[i]*3**(5+i) for i in range(2))
assert (L,B)==(319488,1003520)
A18=[tuple((int(a)+c)%3 for a in w) for c in range(3)
     for w in "00000 00112 01022 01201 02210 02121".split()]
A11=[tuple(map(int,w)) for w in "12020 20022 12112 00011 22101 00100 01122 10202 21210 02221 11001".split()]
for A in (A18,A11):
    assert len(set(A))==len(A)
    rng=[]
    for i in range(6):
        counts=[]
        for js in combinations(range(5),i):
            c=Counter(tuple(w[j] for j in js) for w in A)
            counts+=list(c.values())+[0]*(3**i-len(c))
        lo,hi=min(counts),max(counts);rng.append((lo,hi))
        if len(A)==18:
            if i<=2:assert lo==hi==2*3**(2-i)
            else:assert hi<=2
        else:
            if i<=2:assert lo>=1
            else:assert hi<=1
    print(len(A),"projection ranges",rng)
# Every y in the earlier one-cell swap.
for a,b1,c,d,e in F:
    x,y,z,u,v=[int(t==0) for t in (a,b1,c,d,e)]
    removed=4*x*y+x*(1-v)+y*(1-v)+v*(1-z)
    added=(1-z)*(1-u)+x*z+x*u+y*z+y*u+u*v
    j=x+y+z+u+v
    assert added-removed==(j-1)*(j-2)//2-5*x*y
    if (x*y==0 or j==5):assert added>=removed
cycle=[(0,),(1,),(2,)]
while len(cycle[0])<5:
    cycle=[w+((a-i)%3,) for i,w in enumerate(cycle) for a in range(3)]
assert set(cycle)==set(F) and len(cycle)==243
assert all(sum(x!=y for x,y in zip(a,b))==1 for a,b in zip(cycle,cycle[1:]+cycle[:1]))
assert max(9*i-1 for i in range(2,244))<14**2*4**3
for r in range(1,B+1):
    assert r==1 or (r>=2 and B-r>=17) or (r>=10 and B-r>=1) or r==B
    if r==1:assert (4373*r+1)//2==2187
    if r<B:assert 4374*r//2==2187*r
print("Exchange identity on 243 words, Gray cycle, and capacities at all",B,"demands")
for r in [1,2,7,B-6,B-1,B]:
    print("q, price, proof size:",L+r,P0+2187*r,{1:4373,B:2673}.get(r,4374))

