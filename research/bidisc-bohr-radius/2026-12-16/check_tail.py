"""Cross-check the scalar estimate with a concave tangent tail starting at 49."""
from fractions import Fraction as Q
from math import isqrt
a = Q(7471,24671)
b = Q(9999980047,10**10)
s = Q(60565039681,200000000000)
# For n >= 49, 2 sqrt(n) <= 14 + (n-49)/7 by the square (sqrt(n)-7)^2.
cost = s**49 * (14/(1-s) + s/(7*(1-s)**2))
cost += s*b/a
for n in range(2,49):
    cap = Q(isqrt(4*n*2**160)+1,2**80)
    assert cap**2 >= 4*n
    weight = s**n - (s*a**(n-1) if n <= 12 else 0)
    assert weight > 0
    cost += cap*weight
if 1-cost <= Q(534,10**14):
    raise ArithmeticError("insufficient margin")
print("PASS exact scalar slack > 5.34e-12 with tangent tail from 49")
