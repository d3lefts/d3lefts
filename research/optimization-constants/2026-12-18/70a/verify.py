from fractions import Fraction as F
from math import comb, factorial

def need(p, name):
    if not p:
        raise SystemExit('FAIL: ' + name)

def exp_hi(x, n):
    need(0 <= x < n+2, 'Taylor domain')
    term = F(1)
    s = term
    for k in range(1, n+1):
        term *= x/k
        s += term
    return s + (term*x/(n+1))/(1-x/(n+2))

def atan_interval(x, n):
    s = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))
    t = (-1)**n*x**(2*n+1)/(2*n+1)
    return min(s,s+t),max(s,s+t)

def beta_naive(n,p):
    return sum(F((-1)**k * comb(p,k),n+k) for k in range(p+1))

j=F(31,100)
d=F(94,51)
A=d*d-F(2,3)
B=2*j*d-F(13,6)
D=B*B-4*A*j*j
need(j>0 and d>0 and A>0 and D<0,'positive quadratic')
need((17*exp_hi(2*(j-F(1,34)),24)/8) < F(193,100)**2,'1.93 endpoint')
need((17*sum((2*(j-F(1,34)))**k/factorial(k) for k in range(17))/8) > F(19299,10000)**2,'rounded-down mutant rejected')
D_bad=(2*F(309,1000)*d-F(13,6))**2-4*A*F(309,1000)**2
need(D_bad>0,'decreased quadratic-margin mutant rejected')
for n in (1,2,3,7,16,41):
    for p in (0,1,2,7,16,37):
        need(beta_naive(n+2,p)/beta_naive(n,p)==F(n*(n+1),(n+p+1)*(n+p+2)), 'beta moment')
    
pilo, pihi = atan_interval(F(1,5),12)
qlo,qhi = atan_interval(F(1,239),6)
pi_hi = 16*pihi-4*qlo
need(4*pi_hi*exp_hi(F(1),25)*F(1491,5000)**2 < F(1743,1000)**2, 'optional conditional endpoint')
print('PASS: exact discriminant', D)
print('PASS: C70 < 1.93; both tightened-endpoint controls rejected')
print('PASS: 36 exact beta-moment controls')
print('PASS: 1.743 arithmetic, conditional on external L_sym <= 0.2982')
