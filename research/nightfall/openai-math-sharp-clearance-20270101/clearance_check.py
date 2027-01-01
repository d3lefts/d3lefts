"""Directed rational comparison, no floats in tests. B=1, R=2, delta=1/64."""
from fractions import Fraction as Q
from math import factorial
def exp_bounds(x):
    assert 0<=x<32
    # positive series and a geometric bound from term 121 onward
    t=y=Q(1)
    for k in range(1,121):
        t*=x/k
        y+=t
    return y,y+t*x/121/(1-x/122)
def small_exp_minus_one(x):
    assert 0<=x<1
    return x+x*x/2/(1-x/3)
a=Q(1,129)
log_upper=Q(486,100)
assert exp_bounds(log_upper)[0]>129
C=(a-1+log_upper)/(a-1)**2
floor=1/exp_bounds(4*C)[1]
old=Q(2)**(-128)/exp_bounds(Q(12))[0]
assert floor>2**122*old
print('Certified new floor > 2^122 times old floor.')
for M,bits,s,r in [(30,60,Q(7,3),Q(28,5)),(31,58,Q(7,3),Q(57,10))]:
    E=Q(2)**(-bits)*sum(Q(2)**n/n for n in range(2,M+1))
    noise=exp_bounds(s*s/2)[1]/(1-2/s)*small_exp_minus_one(E)
    tail=exp_bounds(r*r/2)[1]*(2/r)**(M+1)/(1-2/r)
    ratio=(noise+tail)/floor
    assert ratio<1
    print('M',M,'moments',M-1,'epsilon 2^-'+str(bits),'ratio upper (rounded up, millionths)',-((-ratio*10**6)//1))
