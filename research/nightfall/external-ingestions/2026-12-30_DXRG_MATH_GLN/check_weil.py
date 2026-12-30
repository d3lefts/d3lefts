from fractions import Fraction as F
from itertools import product
checks=0
for rr,m,d,c,f,w,t in product((1,2,4,9), (0,1,3), (0,2,5),
                                (0,1,3), (0,2), (0,1,7), (F(1,3),F(1),F(5,2))):
    r=F(rr); X=r*r; h=t/r
    rhs=((1+h)*m+d+h*X*((1+h)*m+d*h)+c*f*(h*h+1/X)*w)/h
    pred=m*X+m+(t+1/t)*((m+d)*r+c*f*w/r)
    assert rhs==pred
    assert pred>=m*X+m+2*((m+d)*r+c*f*w/r)
    checks+=1
for m,d,b,j,R in product(range(4),repeat=5):
    old=max(3*m+2*d,2*b)*(1+j)+R
    new=3*m+2*d+2*b*j+R
    assert new<=old
    assert (new<old)==(3*m+2*d<max(3*m+2*d,2*b) or (j>0 and 2*b<max(3*m+2*d,2*b)))
    checks+=1
print(f'PASS: {checks} exact rational scalar identities and separated-witness comparisons.')
