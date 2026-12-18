from fractions import Fraction as Q

def require(ok):
    if not ok:
        raise SystemExit('replay failed')

J=Q(31,100)
G=Q(94,51)
aa=G**2-Q(2,3)
bb=Q(13,12)-J*G
# Difference of squares is aa*(v-bb/aa)^2+(J^2-bb^2/aa).
require(J>0 and G>0 and aa>0 and J**2-bb**2/aa>0)
# -log(1-z) >= z, so (1-x/N)^(-N) is an upper bound for e^x.
x=2*(J-Q(1,34))
N=4096
upper=Q(17,8)/(1-x/N)**N
require(upper<Q(193,100)**2)
print('PASS: independent square-completion and binomial exponential endpoint')
