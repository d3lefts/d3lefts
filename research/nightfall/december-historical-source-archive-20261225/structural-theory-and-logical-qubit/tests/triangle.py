"""Direct signed partial traces for a four-entry phase table, no numerical SVD."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def f(x):
    a,b,c,d,e,q,t = ((x>>i)&1 for i in range(7))
    return (-1)**((b*q*(d+t)+b*(a+d)*(a+e)+c*q*(a+e+q)+a*t+c*q+q*t)%2)

D = (4,10,24,34,34,34,50,67,77,80,86,91,92,104,109,124,127)
E = (127,126,120,109,104,94,92,91,87,86,77,71,67,64,64,64,36,34,34,26,24,4)
def check(cols,shared,b):
    n = len(cols)
    words = [sum(((u&c).bit_count()%2)<<i for i,c in enumerate(cols))
             for u in range(128)]
    zero, one = {}, {}
    def sign(x):
        return int(f(x+64)!=f(x^17))
    for i,j in product(range(64),repeat=2):
        zero[words[i] | (words[j]<<n)] = f(i)*f(j)
        w = words[i+64] | (words[j+64]<<n) | (shared<<(2*n))
        one[w] = (f(i^17)*f(j^17),2*sign(i)+sign(j))
    assert len(zero)==len(one)==4096 and min(w.bit_count() for w in one)==b
    for k in (b,b+1):
        regions = {w for w in one if w.bit_count()==k}
        if k>b:
            for w in one:
                if w.bit_count()==b:
                    regions.update(w|(1<<j) for j in range(2*n+shared) if not w>>j&1)
        assert len(regions)==(49 if k==b else 1302 if shared else 1386)
        achievers = [0,0]
        entries = 0
        for S in regions:
            discarded = {w&~S:(w&S,v,j) for w,(v,j) in one.items()}
            assert len(discarded)==len(one)
            M = defaultdict(lambda: [0,0,0,0])
            for w,h in zero.items():
                c,v,j = discarded[w&~S]
                M[w&S,c][j] += h*v
            # At most one occupied position in each row and column.
            assert len(M)==len({a for a,b in M})==len({b for a,b in M})
            entries += len(M)
            rows = all(a==b and c==d for a,b,c,d in M.values())
            cols_ok = all(a==c and b==d for a,b,c,d in M.values())
            assert rows or cols_ok
            if k==b:
                assert rows and cols_ok
            mass = [sum(abs(e[j]) for e in M.values()) for j in range(4)]
            assert max(mass)<=1024
            if min(mass)==1024:
                if k==b:
                    achievers[0] += 1
                else:
                    achievers[0] += int(rows and all(a*c==0 for a,b,c,d in M.values()))
                    achievers[1] += int(cols_ok and all(a*b==0 for a,b,c,d in M.values()))
        assert achievers[0] and (k==b or achievers[1])
        print("sites, order, regions, matrix positions, tight sets",2*n+shared,k,
              len(regions),entries,achievers[:k-b+1])

check(D,1,11)
check(E,0,18)
# Let c = cos^2(gamma), u = cos^2(alpha), X = x^2.
# Enumerate rational points of the interpolation, including both endpoint rules.
n = lower = high = 0
for j in range(1,101):
    c = F(j,100)
    for i in range(1,101):
        u = F(i,100)
        X = c*u
        if (1-c)*(1-u)>X:
            continue
        Y = c*u*u+(1-c)*(1-u)**2
        assert X*X<=Y<=X
        n += 1
        if c==1:
            assert Y==X**2
            lower += 1
        if u+c==1 or u==1:
            assert Y==X
            high += 1
assert lower==100 and high==199
# Negative control. At x=1/5 and gamma=pi/4 the other mean dominates.
assert (1-F(1,2))*(1-F(2,25))>F(1,25)
print("interpolation tests, product and plateau endpoints",n,lower,high)
print("small-x invalid continuation rejected")
# For the extension, check the two-sign reduction for all choices of upgraded
# blocks through eight. Averages are computed from the private sign cube.
from itertools import combinations
from math import prod
count = 0
for m in range(2,9):
    for s in range(m-1):
        for d in range(1,(m-s)//2+1):
            active = set(range(s,s+2*d))
            fixed = set(range(s))
            for budget in [s,s+d]:
                reached=set()
                for k in range(budget+1):
                    for allocation in combinations(range(m),k):
                        A = set(allocation)
                        if not fixed<=A:
                            continue
                        # Average over unobserved coordinates in both groups,
                        # at every assignment of the observed ones.
                        fibers=defaultdict(lambda:[0]*4)
                        for signs in product([1,-1],repeat=2*d):
                            key=tuple(signs[i-s] for i in sorted(active&A))
                            u,v=prod(signs[:d]),prod(signs[d:])
                            fibers[key][2*int(u<0)+int(v<0)]+=1
                        shapes={tuple(int(v>0) for v in p) for p in fibers.values()}
                        assert all(len(set(p)-{0})==1 for p in fibers.values())
                        if shapes=={(1,1,1,1)}:
                            reached.add('mean')
                        elif shapes=={(1,1,0,0),(0,0,1,1)}:
                            reached.add('row')
                        elif shapes=={(1,0,1,0),(0,1,0,1)}:
                            reached.add('column')
                        else:
                            raise AssertionError(shapes)
                        count+=1
                assert reached==({'mean'} if budget==s else {'mean','row','column'})
print("eligible group allocations with repeated budgets through eight blocks", count)
