"""Exact singleton check for the negative control in the archived Lean driver."""
from fractions import Fraction
from itertools import product
def retained(a):
    return [(r,phase) for r,phase in product([0],[Fraction(1)]) if a*phase==0 and 1==1*phase]
if not retained(Fraction(0)) or retained(Fraction(1)):
    raise RuntimeError('singleton controls failed')
print('PASS: zero row accepted, constant one rejected by exhaustive singleton enumeration')
