from itertools import product, permutations
from fractions import Fraction
from collections import Counter
from math import prod

def group_product(groups):
    els=list(product(*(g[0] for g in groups)))
    index={x:i for i,x in enumerate(els)}
    tab=[[index[tuple(g[1](a,b) for g,a,b in zip(groups,x,y))] for y in els] for x in els]
    return els,tab

def cyclic(n): return list(range(n)),lambda x,y:(x+y)%n
S3=(list(permutations(range(3))),lambda x,y:tuple(x[y[i]] for i in range(3)))

def subgroups(tab):
    n=len(tab); e=next(i for i in range(n) if all(tab[i][j]==j and tab[j][i]==j for j in range(n)))
    def extend(K,x):
        generators=list(K)+[x]; R=set(K); todo=list(K)
        while todo:
            a=todo.pop()
            for g in generators:
                b=tab[a][g]
                if b not in R: R.add(b);todo.append(b)
        return frozenset(R)
    start=frozenset([e]);seen={start};todo=[start]
    while todo:
        K=todo.pop()
        for x in range(n):
            if x not in K:
                L=extend(K,x)
                if L not in seen:seen.add(L);todo.append(L)
    return e,seen

def audit(groups):
    E,M=group_product(groups); n=len(E); e,subs=subgroups(M)
    total=0;non_normal=0;cuts=0;rects=0
    for K in subs:
        cosets=[frozenset(M[x][k] for k in K) for x in range(n)]
        distinct=set(cosets)
        assert len(distinct)*len(K)==n
        for x in range(n):
            assert len(cosets[x])==len(K)
            for xp in range(n):
                counts=Counter(cosets[t] for t in cosets[x]&cosets[xp])
                for y in distinct:
                    assert Fraction(counts[y],len(K))==int(cosets[x]==cosets[xp]==y)
                    total+=1
        if any(frozenset(M[k][x] for k in K)!=cosets[x] for x in range(n)):non_normal+=1
        priv=[{k for k in K if all(E[k][j]==E[e][j] for j in range(len(groups)) if j!=i)} for i in range(len(groups))]
        D={e}
        for P in priv:D={M[d][k] for d in D for k in P}
        assert len(D)==prod(map(len,priv))
        for C in distinct:
            comps={frozenset(M[x][d] for d in D) for x in C}
            assert len(comps)*len(D)==len(K)
            for R in comps:
                projections=[{E[x][i] for x in R} for i in range(len(groups))]
                assert prod(map(len,projections))==len(R)
                assert set(product(*projections))=={E[x] for x in R}
                rects+=1
        for mask in range(1,(1<<len(groups))-1):
            if not mask&1:continue
            I=[i for i in range(len(groups)) if mask>>i&1]; J=[i for i in range(len(groups)) if not mask>>i&1]
            ka={k for k in K if all(E[k][j]==E[e][j] for j in J)}
            kb={k for k in K if all(E[k][i]==E[e][i] for i in I)}
            d=len(K)//(len(ka)*len(kb))
            rows={}
            for x in K:
                a=tuple(E[x][i] for i in I); b=tuple(E[x][j] for j in J)
                rows.setdefault(a,set()).add(b)
            rowsets={frozenset(r) for r in rows.values()}
            assert len(rowsets)==d
            assert all(not a&b for a in rowsets for b in rowsets if a!=b)
            assert set(map(len,rowsets))=={len(kb)}
            assert set(Counter(frozenset(r) for r in rows.values()).values())=={len(ka)}
            cuts+=1
    return len(subs),non_normal,total,rects,cuts

def noise_audit(groups):
    E,M=group_product(groups); n=len(E)
    e=next(i for i in range(n) if all(M[i][j]==j and M[j][i]==j for j in range(n)))
    inv=[next(j for j in range(n) if M[i][j]==M[j][i]==e) for i in range(n)]
    idxs=[{v:i for i,v in enumerate(g[0])} for g in groups]
    def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def conj(a):return (a[0],-a[1])
    count=0; qchecks=0; tchecks=0
    for mode in range(3):
        amps=[((i+mode)%4-1,(2*i+mode)%3-1) if mode!=0 else (int(i%3==0),0) for i in range(n)]
        weights=[a*a+b*b for a,b in amps]; Z=sum(weights)
        assert Z>0
        for x in range(n):
            physical={M[x][k]:amps[k] for k in range(n)}
            for t in range(n):
                assert physical[t]==amps[M[inv[x]][t]]
                count+=1
                for xp in range(n):
                    expected=mul(amps[M[inv[x]][t]],conj(amps[M[inv[xp]][t]]))
                    actual=mul(physical[t],conj({M[xp][k]:amps[k] for k in range(n)}[t]))
                    assert actual==expected
                    qchecks+=1
        for t in range(n):
            assert sorted(M[inv[x]][t] for x in range(n))==list(range(n))
            assert sum(weights[M[inv[x]][t]] for x in range(n))==Z
        p=[prod((idxs[j][x[j]]+mode)%3 for j in range(len(groups))) for x in E]
        assert sum(p)>0
        joint=Counter()
        for x,t,k in product(range(n),repeat=3):
            u=M[t][x]; yprime=M[t][M[x][k]]
            joint[u,t,yprime]+=p[x]*weights[k]
        for u,t,yprime in product(range(n),repeat=3):
            assert joint[u,t,yprime]==p[M[inv[t]][u]]*weights[M[inv[u]][yprime]]
            tchecks+=1
    return count,qchecks,tchecks

if __name__ == "__main__":
    s=[audit(gs) for gs in [[cyclic(2)]*3,[S3,cyclic(2)],[S3,S3],[S3,cyclic(2),cyclic(2)]]]
    print(s)
    totals=tuple(map(sum,zip(*s)))
    assert totals==(146,92,988512,1819,286)
    print("subgroup totals",totals)
    s=[noise_audit(gs) for gs in [[cyclic(2)]*2,[S3,cyclic(2)],[S3,cyclic(2),cyclic(2)],[S3,S3]]]
    print(s)
    totals=tuple(map(sum,zip(*s)))
    assert totals==(6096,186816,186816)
    print("noise totals",totals)
