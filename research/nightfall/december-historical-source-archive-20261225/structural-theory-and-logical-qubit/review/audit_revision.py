"""External-to-package referee tests. Python 3.11+ standard library, no local imports.
Physical bit order is exactly the order on page 7. Each list position is distinct.
Run with assertions enabled. This is a finite check, not a proof for unbounded m.
"""
from collections import Counter,defaultdict,deque
from itertools import combinations,product
from functools import reduce
from operator import xor
from math import isqrt
from fractions import Fraction as R
D=(4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127,64)
C=(127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4)
G=(65,68,72,81,93,98,126)
V=(1,3,32,60,27,46,43)
def dot(a,b):return (a&b).bit_count()&1
def lin(a,x):return sum(dot(v,x)<<j for j,v in enumerate(a))
def span(A):
    S={0}
    for v in A:
        if v not in S:S|={z^v for z in S}
    return S
def rank(A):return len(span(A)).bit_length()-1
def f(x):
    a,b,c,d,e,q,t=[(x>>i)&1 for i in range(7)]
    return (b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2
def distances(A,M,r):
    # BFS with every character on mandatory sites as a distance-zero source.
    init = sorted(span(v for j,v in enumerate(A) if (M>>j)&1))
    dist=dict.fromkeys(init,0);queue=deque(init)
    while queue:
        l=queue.popleft()
        for v in set(A):
            if v^l not in dist:
                dist[v^l]=dist[l]+1
                queue.append(v^l)
    assert len(dist)==1<<r
    return [M.bit_count()+dist[x] for x in range(1<<r)]
def short_relations(A):
    rel=[]; circuit=[];ranks=[]
    for size in range(1,5):
        for I in combinations(range(len(A)),size):
            if reduce(xor,(A[i] for i in I))==0:
                I=sum(1<<j for j in I)
                rel.append(I)
                if not any(e&I==e for e in circuit):circuit.append(I)
        ranks.append(rank(rel))
    reachable=1
    for _ in range(len(A)):
        for e in circuit:
            if e&reachable:reachable|=e
    return ranks,reachable==(1<<len(A))-1
def local(A,expected):
    r=rank(A);assert r==7
    w=[lin(A,x) for x in range(128)]
    minwt=min(s.bit_count() for s in w[1:])
    dr,connected=short_relations(A)
    ds=[distances(A,M,7) for M in w]
    eta=list(map(max,ds))
    internal=next(i for i in range(24) if rank(x for x in range(64) if eta[x]<=i)==6)
    d=min(s.bit_count() for s in w[64:])
    measured=minwt,dr[-2:],eta[0],internal,d,connected
    assert measured==expected
    assert [g for g in range(64,128) if w[g].bit_count()==d]==list(G)
    for g,v in zip(G,V):
        assert [j for j in range(128) if not w[j]&w[g]]==[0,v]
        assert eta[g]==d+1
    for g in range(64,128):
        assert w[g].bit_count()+7-rank(a for a in A if dot(a,g))>=d+1
    # Perturbation of the table that must fail a kernel test.
    assert any(lin(A,v^1)&w[g] for g,v in zip(G,V))
    if A==D:
        assert rank(i for i,s in enumerate(w) if s.bit_count()<=6)==7
        J=span((1,39,43,46,59))
        assert J=={x for x in range(64) if not dot(34,x)}
        assert all(eta[i]<=6 for i in J if i in (1,39,43,46,59))
        assert set(J)==span(i for i in range(64) if eta[i]<=6)
        assert [x for x in range(128) if dot(x,34) and w[x].bit_count()<=6]==[27]
        assert min(ds[27][1],ds[27][35])==7
        assert len(span((*J,27,65)))==128
        for g in (27,65):
            assert w[g].bit_count()<=6
            groups=Counter()
            for x in range(128):groups[min(x^y for y in J)]+=(-1)**((x==0)+(x==g))
            assert sorted(groups.values())==[30,30,32,32]
        for g in G:
            vals=Counter()
            for x in range(64):vals[w[g]&w[x]]+=(-1)**(x==0)
            assert sum(map(abs,vals.values()))==62
    print('PASS local',len(A),measured,'characters',sum(map(len,ds)),flush=True)
def pairs():
    M=[reduce(xor,(v for g,v in zip(G,V) if (g>>i)&1),0) for i in range(7)]
    assert M==[38,5,51,16,12,5,0] and reduce(xor,V)==0
    assert all(not dot(lin(M,x),x) for x in range(128))
    assert all(f(x)^f(x^g)^f(x^v)^f(x^g^v)==1 for x in range(128) for g,v in zip(G,V))
    flip=[sum(f(x)^f(x^v) for x in range(64)) for v in V]
    print('PASS alternating rows',M,'flip counts',flip,flush=True)
    assert flip==[24,24,24,24,24,24,32]
    # Symbolic parity expansion in the Boolean algebra of symmetric entries.
    # A monomial is a bit set of entries, so multiplication is set union.
    for m in (1,2,3):
        n=6*m+1
        def symbols(g,v):
            for i in range(n):
                for j in range(i,n):
                    if ((g>>i)&(v>>j)&1)^((i!=j)&(g>>j)&(v>>i)&1):yield 1<<(n*i+j)
        total=set()
        for ids in product(range(7),repeat=m):
            g=(1<<(6*m))|sum((G[k]&63)<<(6*i) for i,k in enumerate(ids))
            row={0}
            for i,k in enumerate(ids):
                new=set()
                for e in [0,*symbols(g,V[k]<<(6*i))]:
                    for prev in row:new.symmetric_difference_update([prev|e])
                row=new
            total^=row
        assert total=={0}
        print('PASS parity polynomial = 1, blocks',m,'symmetric entries',n*(n+1)//2,flush=True)
def gate():
    allm=range(1,128)
    triples=set()
    for i,j,k in combinations(allm,3):
        if i^j==k:continue
        if j<=i^j and k<=min(k^i,k^j,k^j^i):triples.add((i,j,k))
    assert len(triples)==11811
    # Record every value of all seven four-point differences. Quotient by
    # per-direction constants of even total parity, a 6-dimensional subspace.
    sig=set();target=1<<889
    for i,j,k in triples:
        truth=[dot(x,i)&dot(x,j)&dot(x,k) for x in range(128)]
        a=0;par=0
        for g,v in zip(G,V):
            d=truth[g]^truth[v]^truth[g^v];par^=d
            for x in range(1,128):
                a=(a<<1)|(truth[x]^truth[x^g]^truth[x^v]^truth[x^g^v]^d)
        sig.add(a|(par<<889))
    assert len(sig)==10969 and target not in sig and not any((target^a) in sig for a in sig)
    print('PASS cubic classes',len(triples),'signatures',len(sig),'exclusion of <=2',flush=True)
    Y=[{y for y in allm if dot(y,g) and dot(y,v)} for g,v in zip(G,V)]
    synd={y:sum(y<<(7*j) for j,c in enumerate(Y) if y in c) for y in allm}
    # In each allowed six-set all masks must sum to 0. Check every combination.
    indexcount=0;survive=set()
    for subset in Y:
        assert len(subset)==32
        completion=defaultdict(list)
        for size in range(3):
            for ext in combinations(set(allm)-subset,size):
                completion[reduce(xor,(synd[y] for y in ext),0)].append(ext)
        for a,b,c,d,e,h in combinations(subset,6):
            if a^b^c^d^e^h:continue
            indexcount+=1
            key=synd[a]^synd[b]^synd[c]^synd[d]^synd[e]^synd[h]
            for ext in completion.get(key,()):
                survive.add(frozenset((a,b,c,d,e,h)+ext))
    sums=[sum(len(u&s)//2 for s in Y) for u in survive]
    assert indexcount==194432 and sorted(sums)==[8]*6
    odd=(3,17,27,31,32,39,49,85,88)
    def phase(x):return (sum(dot(y,x) for y in odd)+2*dot(119,x)+2*dot(122,x))%8
    assert all((phase(x)-phase(x^g)-phase(x^v)+phase(x^v^g))%8==4 for x in range(128) for g,v in zip(G,V))
    print('PASS indexed six-sets',indexcount,'homogeneous survivors',len(survive),'half totals',sums,flush=True)

def real_order(A,B):
    # Compare exact values a+b*sqrt(2).
    a,b=A[0]-B[0],A[1]-B[1]
    if a*b>=0:return a+b
    return (1 if a>0 else -1)*(a*a-2*b*b)
def group_value(S,X,Y,upper_test=None):
    # Trace the complement by joining physical words on identical complement
    # substrings, without constructing a kernel or assuming block factorization.
    # Each half input holds (physical word, real and imaginary phase).
    other={word&~S:(word&S,phase) for word,phase in Y}
    assert len(other)==len(Y)
    entries={};right={}
    for word,(a,b) in X:
        k=word&~S
        if k not in other:continue
        j,(c,d)=other[k];i=word&S
        if i not in entries:entries[i]=[j,0,0,0]
        if j not in right:right[j]=i
        assert entries[i][0]==j and right[j]==i
        entries[i][1]+=a*c+b*d
        entries[i][2]+=b*c-a*d
        entries[i][3]+=1
    # At most one per row and column has been verified. Norms add exactly.
    v=w=0
    if upper_test is not None:
        # At b+1 bound each modulus by fibre size / sqrt(2).
        # Losing regions can contain sqrt(20), so avoid a field assumption.
        eq=True
        assert sum(L for _,a,b,L in entries.values())==4096
        for _,a,b,L in entries.values():
            q=a*a+b*b
            upper_test.add(q)
            assert 2*q<=L*L
            eq &= 2*q==L*L
        return eq
    for _,a,b,L in entries.values():
        q=a*a+b*b
        if isqrt(q)**2==q:v+=isqrt(q)
        else:
            assert 2*isqrt(q//2)**2==q
            w+=isqrt(q//2)
    return v,w
def physical(A):
    common=A==D
    B=A[:-1] if common else A
    b=11 if common else 18
    length=len(B)*2+common
    lo=[];hi=[];plain=[];one=[]
    for t in range(2):
        for x,y in product(range(64),repeat=2):
            i,j=x+64*t,y+64*t
            mask=lin(B,i)|(lin(B,j)<<len(B))|((t*common)<<(2*len(B)))
            (hi if t else lo).append((mask,((1,0),(0,1))[f(i)^f(j)]))
            if t:plain.append((mask,(1,0)))
            else:one.append((mask,(1 if i or j else -1,0)))
    res={b:set(),b+1:set()}
    for w,_ in hi:
        k=w.bit_count()
        if k>b+1:continue
        res[k].add(w)
        if k==b:
            res[b+1].update(w|(1<<j) for j in range(length) if not w&(1<<j))
    assert [len(res[i]) for i in (b,b+1)]==[49,1302 if common else 1386]
    for k,sets in res.items():
        if k==b+1:
            qs=set()
            ties=sum(group_value(S,lo,hi,qs) for S in sorted(sets))
            assert ties>0
            print('PASS actual trace',length,'sites, k',k,'eligible',len(sets),'max = 1/sqrt(2), ties',ties,'radicands',sorted(qs),flush=True)
            continue
        best=(-1,0);hits=0
        for S in sorted(sets):
            val=group_value(S,lo,hi)
            comp=real_order(val,best)
            if comp>0:best,hits=val,1
            if comp==0:hits+=1
            if k==b:
                assert group_value(S,one,plain)==(4094,0)
        assert best==((960,1088) if k==b else (0,2048))
        print('PASS actual trace',length,'sites, k',k,'eligible',len(sets),'best (a+b sqrt(2))/4096',best,'ties',hits,flush=True)
    # Supply a full-rank b+2 region and check that both projections are injective.
    S=min(res[b])
    for block in (0,1):
        for j in range(len(B)):
            U=S|(1<<(j+block*len(B)))
            if len({word&U for word,_ in lo})>len({word&S for word,_ in lo}):
                S=U;break
    assert S.bit_count()==b+2 and len({word&S for part in (lo,hi) for word,_ in part})==8192
    assert {word&~S for word,_ in lo}=={word&~S for word,_ in hi}
    print('PASS classical spanning and complement support, region',S,'k',S.bit_count(),flush=True)
def sharp():
    # Five private bits repeated twice, t repeated six times, one total parity.
    A=(1,1,2,2,4,4,8,8,16,16)+6*(32,)+(63,)
    words=[lin(A,x) for x in range(64)]
    d=[distances(A,w,6) for w in words]
    assert max(d[0])==3 and all(max(d[g])==5 for g in [1,2,4,8,16])
    checks=[(3<<(2*i)) for i in range(5)]+[(1<<10)|(1<<j) for j in range(11,16)]+[sum(1<<i for i in [0,2,4,6,8,10,16])]
    assert len(A)-rank(A)==rank(checks)==11
    for M in checks:
        assert all(not dot(M,w) for w in words) and M.bit_count()<=7
        assert rank(a for j,a in enumerate(A) if M>>j&1)==M.bit_count()-1
    assert reduce(int.__or__,checks)==(1<<17)-1 and all(M&checks[-1] for M in checks)
    assert [g for g in range(32,64) if words[g].bit_count()<=7]==[32]
    S=words[32]
    assert S.bit_count()==7
    bins=Counter((words[x]&S,x&1) for x in range(32))
    assert sorted(bins.values())==[8,8,8,8]
    y=sum(1<<i for i in [0,2,4,6,8,10,11,12])
    assert min((y^w).bit_count() for w in words)==8
    assert all(w&3!=y&3 for w in words)
    # A control with a smaller distance would not certify invisible cross terms.
    assert min(((y^1)^w).bit_count() for w in words)<=7
    print('PASS sharpness support, counts',sorted(bins.values()),'minimum distance 8, pair separates, smaller distance control',flush=True)
    # Independent exact limit check on Bloch coordinates: trace distance squared
    # after dephasing divided by trace distance squared before dephasing.
    n=0
    for v in (R(1,7),R(3,5),R(1)):
        for x,y,z in product(range(-4,5),repeat=3):
            if x*x+y*y+z*z>16:continue
            a=(4-x)**2+y*y
            assert v*v*a+z*z>=v*v*(a+z*z)
            n+=1
    print('PASS Bloch inverse samples',n,flush=True)
if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required')
    local(D,(5,[5,11],3,7,6,True));local(C,(5,[9,15],3,8,9,True))
    pairs()
    gate()
    physical(D);physical(C)
    sharp()
    print('PASS referee calculations')
