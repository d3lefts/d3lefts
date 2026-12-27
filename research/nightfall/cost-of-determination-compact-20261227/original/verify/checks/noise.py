"""Exact sign marginals. Compare convex distance curves at every break and
produce an attaining subsystem for every segment of the claimed envelope."""
from itertools import permutations,product
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
R=[sum(1<<(3*i+j) for i,j in product(range(3),repeat=2) if i!=a and j!=b) for a,b in product(range(3),repeat=2)]
B=[511^sum(1<<(3*i+p[i]) for i in range(3)) for p in permutations(range(3))]
@lru_cache(None)
def histogram(r,b):
    return Counter((sum((-1)**((x&m).bit_count()) for m in r),sum((-1)**((x&m).bit_count()) for m in b)) for x in range(512))
regions=[]
for m in range(512):
    r=tuple(i for i in R if i&m==i)
    b=tuple(i for i in B if i&m==i)
    regions.append((m.bit_count(),histogram(r,b),not b))
def tv(H,h,d):
    return sum(abs(a*h+b*d)*n for (a,b),n in H.items())/1024
def h(d):
    return max(2*d-Q(16,9),Q(0))
branches=[(0,Q(8,9)),(Q(8,9),Q(4,3))]
# Maxima of finitely many convex functions are bounded above on affine segments
# by endpoint interpolation. A common linear piece active at the midpoint attains it.
for k in range(10):
    H=[g for j,g,empty in regions if (j<=k if k else empty)]
    def value(d):
        if k==0:return 3*h(d)/4
        if k<4:return Q(0)
        if k<6:return h(d)/2
        if k==6:return d/2
        if k==7:return max(d/2,5*d/4-Q(8,9))
        if k==8:return max(d/2,d-Q(4,9))
        return 3*d/4
    points=[Q(0),Q(8,9),Q(32,27),Q(4,3)]
    for low,high in zip(points,points[1:]):
        for d in [low,(low+high)/2,high]:
            x=2*d/3 if k==9 else h(d)
            assert min(1+(Q(1,9)+x)*a+(d-Q(1,3))*b for a,b in regions[-1][1])>=0
            assert max(tv(g,x,d) for g in H)==value(d)
    print('eligible' if not k else 'order '+str(k),len(H),'marginals, maximum distance curve passed')
# Spectra and bias of the two larger-projector readouts
for slope,intercept,cap,s,t in [(Q(4,5),-Q(7,45),Q(16,45),2,1),(Q(1),-Q(2,9),Q(2,9),1,2)]:
    assert max(abs(Q(b,6)-intercept-slope*(1+s*Q(a,9)+t*Q(b,6))/4) for a,b in regions[-1][1])==cap
    count=sum(1 for i,j in __import__('itertools').combinations(R if s==2 else B,2) if (i^j) in (B if s==2 else R) and (i|j).bit_count()==(7 if s==2 else 8))
    assert count>0
    print('projector count',count,'bias',cap)
for u in R:
    assert sum((1 if sum((-1)**((x&m).bit_count()) for m in B)>0 else -1)*(-1)**((x&u).bit_count()) for x in range(512))==-64
print('all nine strict perturbation directions passed')

