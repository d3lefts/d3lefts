"""Rational and symbolic controls on the additional finite calculations."""
from itertools import product,combinations
from fractions import Fraction as F
from math import factorial,prod
import sympy as s
a,b,c=s.symbols('a b c')
assert s.expand(9*(1-a+b/3-c/27)-(3*a-2*b+c/3)-F(2,3)*(2-a-b+c/2)-F(68,9)*(1-3*a/2+3*b/4-c/8)-(2-c)/18)==0
def bj(j):
    return F(4,27)**(j//3)*(1,F(1,3),F(2,9))[j%3]
def partial(c):
    return 3*c+sum(2*c**j/factorial(j)/bj(j) for j in range(3,19,2))
c=F(7760249,25000000)
def tail(c):return 2*(3*c)**19/factorial(19)/(1-(3*c)**2/420)
assert partial(c)+tail(c)<1<partial(c+F(1,10**8))
print('Werner conditional arithmetic: exact trace combination, positive rational remainder')
for d in range(1,5):
    p=[F(i+1,2*i+1) for i in range(1,d+1)]
    q=[1-t for t in p]
    r=[F(1,3+i) for i in range(d)]
    K=[x/y for x,y in zip(p,q)]
    C=2*prod(1+x for x in K)/2**d/(1+prod(K))
    def value(signs):
        X=[p[i] if t else q[i] for i,t in enumerate(signs)]
        Y=[q[i] if t else p[i] for i,t in enumerate(signs)]
        return F(2,2**d)/(prod(X)+prod(Y))
    assert min(map(value,product(range(2),repeat=d)))==C
    assert prod(r)**2/(prod(p)+prod(q))==C*prod(2*x*x for x in r)/2
# Exact ternary moment in Z[w], w^2+w+1=0. Test all entries up to d=3.
for d in (1,2,3):
    for I,J in product(list(product(range(2),repeat=d)),repeat=2):
        sums=[0]*3
        for x in product(range(3),repeat=d):
            sign=2 if sum(x)%3==0 else -1
            sums[sum(t*(i-j) for t,i,j in zip(x,I,J))%3]+=sign
        expected=3**d if (all(I) and not any(J))or(all(J) and not any(I)) else 0
        assert sums[0]-sums[2]==expected and sums[1]==sums[2]
print('Ternary scores: three complete moment tables and four condition-number checks')
# Truth table of the binary [3,2,2] tensor square viewed as even rows and columns.
Z=[x for x in range(512) if all((x&m).bit_count()%2==0 for m in (7,56,448,73,146,292))]
W={x for x in Z if x.bit_count()<=4}
assert len(Z)==16 and len(W)==10 and {x^y for x in W for y in W}==set(Z)
assert all(x&y for x in Z for y in Z if x*y)
D=set()
for mask in range(512):
    if mask.bit_count()<=4:
        for t in range(512):
            if t&~mask:continue
            char=tuple((x&t).bit_count()%2 for x in Z)
            D.update((u,char) for u in Z if not (u&~mask))
assert len(D)==160
assert len({(u^v,tuple(a^b for a,b in zip(p,q))) for u,p in D for v,q in D})==256
print('Direct and two-product dimensions: 160 and 256')
# Capacity and conditional generation on finite additive image tuples.
for n in range(2,9):
    for d in [2,3,4]:
        counts=[0]*n
        for x in product(range(n),repeat=d):counts[sum(x)%n]+=1
        assert set(counts)=={n**(d-1)}
print('21 additive image fibre laws')
# Triangular interpolation at and between knots, and splitting identity.
def at(h,t,rev):
    n=len(h)
    def kernel(x):return max(0,1-abs(x))
    return sum(x*((1-y) if rev else y)*kernel(t-(i-j if rev else i+j+1))for i,x in enumerate(h)for j,y in enumerate(h))
for n in range(2,5):
    for h in product((F(0),F(1,2),F(1)),repeat=n):
        for rev in [0,1]:
            for k in range(-n if rev else 0,n if rev else 2*n):
                assert 3*at(h,k+F(1,3),rev)==2*at(h,k,rev)+at(h,k+1,rev)
        d=[(F(2,5)-F(3*i,8*n))*v for i,v in enumerate(h)]
        for k in range(2*n-1):
            pairs=[(i,j)for i in range(n) for j in range(n)if i+j==k]
            assert sum(h[i]*d[j] for i,j in pairs)==(F(2,5)-F(3*k,16*n))*sum(h[i]*h[j] for i,j in pairs)
print('117 finite grids', 'with rational knot tests and split identity')
