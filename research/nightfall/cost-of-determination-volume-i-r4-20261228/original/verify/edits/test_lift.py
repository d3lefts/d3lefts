"""Smoke tests of the callable lift on rational readings, including both reversal cases."""
from lift import certificate
from fractions import Fraction as F
from itertools import product
from math import prod
def test(p,nodes,alpha):
    L=certificate(p,nodes,alpha)
    for x in ([-3,2,5,1][:p],[F(1,3),-7,F(5,2),3][:p]):
        y=[sum(t**i*v for i,v in enumerate(x)) for t in nodes]
        v=L(y);assert type(v) is F
        assert v==prod(v**k for v,k in zip(x,alpha)),(p,nodes,alpha)
    for i in range(p):
        z=[2*t**i for t in nodes]
        for j,k in [(0,-1),(2,5)]:
            y=z[:];y[j]=F(1,7);y[k]=-19
            v=L(y);assert type(v) is F
            assert v==0,(p,nodes,alpha,i,j,k)
    return 2+2*p
for p,n in [(3,7),(4,10)]:
    for X in [list(range(-(n//2),n-n//2)),[F(2*i+1,3) for i in range(n)]]:
        count=number=0
        for alpha in product(range(4),repeat=p):
            m=max(alpha)
            if sum(alpha)!=m+3 or alpha.count(m)<2:continue
            count+=test(p,X,alpha);number+=1
        assert number==(6 if p==3 else 19)
        count+=test(p,X+[F(1001,9)],(3,)*p)
        print('p',p,'zero' if 0 in X else 'nonzero','minimal',number,'with multiple, evaluations',count,flush=True)
try:certificate(3,range(7),(2,1,1))
except ValueError:print('PASS invalid exponent vector rejected')
else:raise ValueError("invalid target accepted")


L=certificate(3,range(1,8),(2,2,1))
assert L([2+3*t+5*t*t for t in range(1,8)])==180
assert L([-10,6,9,12,15,18,88])==0
print('PASS Section 11.10, clean value 180 and two replacements on one axis')
