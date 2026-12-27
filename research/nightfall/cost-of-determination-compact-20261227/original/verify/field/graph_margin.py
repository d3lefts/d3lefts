"""Run with Python 3. Rational slope and cutoff control, section 8."""
from fractions import Fraction as F
from itertools import product
a=(F(4,5),F(1,5),F(1,5))
def norm2(v): return sum(x*x for x in v)
# Q = identity, g = -1. Shifted metric is positive iff residual norm < 1.
count=0
for i,j in product(range(11),repeat=2):
    t,c=F(i,10),F(j,10)
    for err in product([F(-1,25),F(1,25)],repeat=3):
        v=[(1-t*c)*x+t*y for x,y in zip(a,err)]
        assert norm2(v)<1
        count+=1
assert norm2([2*x for x in a])>1 # wrong sign of the graph replacement
# An arbitrarily narrow linear taper can violate the margin even at small height.
assert norm2([10*x for x in a])>1
print('PASS', count, 'rational graph slopes and two failure controls')
