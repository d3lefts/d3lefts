"""Exact finite audit, two constructions. Python stdlib only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod

# P[j] is a bitmask of strict ancestors of j.
def close(P, mask):
    return mask | or_all(P[i] for i in range(len(P)) if mask >> i & 1)

def or_all(xs):
    z=0
    for x in xs: z |= x
    return z

# A: direct enumeration of order ideals, binomial precursor formula.
def direct(n, t):
    weights={():1}
    levels=[weights]
    for j in range(n):
        out=defaultdict(int)
        for P,w in weights.items():
            for I in range(1<<j):
                if close(P,I)!=I: continue
                p=I.bit_count()
                m=(I & ~or_all(P[i] for i in range(j) if I>>i&1)).bit_count()
                a=sum(comb(p-m,k-m)*t[k] for k in range(m,p+1))
                out[P+(I,)]+=w*a
        weights=dict(out);levels.append(weights)
    return levels

# B: enumerate each forward-edge DAG, compute reachability with set traversal.
# This implementation never calls close(), direct(), or the precursor formula.
def hidden(n,t):
    out=defaultdict(int)
    for rows in product(*(range(1<<j) for j in range(n))):
        ancestors=[]
        for j in range(n):
            todo=[i for i in range(j) if rows[j]>>i&1]; seen=set()
            while todo:
                i=todo.pop()
                if i in seen: continue
                seen.add(i)
                todo.extend(k for k in range(i) if rows[i]>>k&1)
            ancestors.append(sum(1<<i for i in seen))
        out[tuple(ancestors)]+=prod(t[r.bit_count()] for r in rows)
    return dict(out)

def h(P, subset):
    degrees={i:0 for i in subset}
    for i,j in combinations(subset,2):
        if P[j]>>i&1: degrees[i]+=1;degrees[j]+=1
    return all(d==1 for d in degrees.values())

def audit(n,t):
    A=direct(n,t);C=direct(n,list(map(abs,t)))
    assert A[n]==hidden(n,t)
    assert C[n]==hidden(n,list(map(abs,t)))
    f=[sum(comb(j,k)*t[k] for k in range(j+1)) for j in range(n)]
    g=[sum(comb(j,k)*abs(t[k]) for k in range(j+1)) for j in range(n)]
    assert all(f) and sum(A[n].values())==prod(f)
    assert sum(C[n].values())==prod(g)
    S=lambda m:F(sum(map(abs,A[m].values())),abs(prod(f[:m])))
    for m in range(n):
        B=F(prod(g[m:]),abs(prod(f[m:])))
        assert S(m)<=S(n)
        # Check domination separately for every suffix relation pattern.
        suffixA=defaultdict(int);suffixC=defaultdict(int)
        for P,w in A[n].items(): suffixA[tuple(x>>m for x in P[m:])]+=abs(w)
        for P,w in C[n].items(): suffixC[tuple(x>>m for x in P[m:])]+=w
        for P,w in suffixA.items():
            assert F(w,abs(prod(f)))<=S(m)*B*F(suffixC[P],prod(g))
        # The global 2+2 density inequality, including early sample error.
        subsets=list(combinations(range(n),4)); denom=len(subsets)
        v=F(sum(abs(w)*sum(h(P,I) for I in subsets) for P,w in A[n].items()),abs(prod(f))*denom)/S(n)
        q=F(sum(w*sum(h(P,I) for I in subsets) for P,w in C[n].items()),prod(g)*denom)
        early=1-F(comb(n-m,4),denom)
        assert v<=early+B*S(m)/S(n)*q
    print(f'n={n}, couplings={t}: {len(A[n])} labelled posets; S_n={S(n)}; 2+2 variation={v}; classical={q}; all suffix inequalities PASS')

if __name__=='__main__':
    # Common scale 2 or 5 is immaterial: t0 can be normalized to 1.
    for t in ([2,-1,2,0,0,0],[5,-2,1,-1,2,-1],[1,1,1,1,1,1]): audit(6,t)
    perms=[]
    for p in permutations(range(4)):
        P=tuple(sum(1<<i for i in range(j) if p[i]<p[j]) for j in range(4))
        if h(P,range(4)): perms.append(p)
    assert perms==[(2,3,0,1)]
    print('Minkowski 1+1 diamond: exact induced 2+2 probability = 1/24')
