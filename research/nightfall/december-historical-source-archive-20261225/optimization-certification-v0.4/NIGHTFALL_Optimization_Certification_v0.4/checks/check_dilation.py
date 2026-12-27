"""Small exact adversarial checks for rounding, integer windows and grid refinement."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from pathlib import Path
import runpy
windows = runpy.run_path(str(Path(__file__).with_name('check_windows.py')))
parts = windows['compositions']
power = windows['power']

def dilation_test():
    count = extreme = 0
    for D in range(1,5):
        for M in range(1,7):
            R=M+D-1
            grid=list(parts(M,D))
            largest=0
            for p in parts(R,D):
                # Independently minimize over every M-grid point supported on p.
                best=min(max(Q(q[i]*R,p[i]*M) for i in range(D) if p[i])
                         for q in grid if all(pi or not qi for pi,qi in zip(p,q)))
                if p==(M,)+(1,)*(D-1):
                    assert best==Q(R,M)
                    extreme+=1
                largest=max(largest,best)
                count+=1
            assert largest==Q(R,M)
    print('PASS exact minimal dilation',count,'input vectors, sharp witnesses',extreme)

def widths():
    count = ties = band = 0
    for n,r in product(range(1,42),range(2,12)):
        K=r*(n-1)+1
        scores={w:Q((n+w-1)*(w+r-1),n*w) for w in range(1,K+1)}
        best=min(scores.values())
        actual={w for w in scores if scores[w]==best}
        h=(n-1)*(r-1)
        assert actual=={w for w in scores if w*(w-1)<=h<=w*(w+1)}
        count+=1
        ties+=len(actual)>1
    for n,r,s in product(range(1,5),range(2,6),range(1,5)):
        K=r*(n-1)+1
        for a in range(K):
            for w in range(1,K-a+1):
                W=s*(w+r-1)-r+1
                image={s*k+sum(u) for k in range(a,a+w) for u in product(range(s),repeat=r)}
                assert image==set(range(s*a,s*a+W))
                assert s*a+W <= r*(s*n-1)+1 and Q(n,w+r-1)==Q(s*n,W+r-1)
                band+=1
    print('PASS minimizing integer windows',count,'including ties',ties,'band refinements',band)

@lru_cache(None)
def minima(n,d,r,M):
    loc=list(product(range(n),repeat=d))
    K=r*(n-1)+1
    groups=[[list(product(*(range(i,i+w) for i in a))) for a in product(range(K-w+1),repeat=d)]
            for w in range(1,K+1)]
    opt=[None]*(K+1)
    for masses in parts(M,n**d):
        c=power(dict(zip(loc,masses)),r)
        assert sum(c.values())==M**r
        vals=[max(sum(c[k] for k in cell) for cell in cells)*Q(n,w+r-1)**d/M**r
              for w,cells in enumerate(groups,1)]
        for j,x in enumerate(vals+[max(vals)]):
            opt[j]=x if opt[j] is None else min(opt[j],x)
    return opt

def grids():
    count=0
    for n,d in ((1,1),(2,1),(3,1),(4,1),(2,2)):
        for r,M in product(range(2,5),range(1,6)):
            for B in (M+1,2*M):
                test=zip(minima(n,d,r,M),minima(n,d,r,B))
                for coarse,fine in test:
                    assert coarse<=Q(M+n**d-1,M)**r*fine
                    count+=1
    print('PASS exact finite lower endpoints against other grids, single and all bands',count)
if __name__=='__main__':
    assert __debug__
    dilation_test()
    widths()
    grids()
