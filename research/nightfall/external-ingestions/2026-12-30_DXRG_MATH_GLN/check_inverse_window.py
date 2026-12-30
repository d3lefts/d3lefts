from flint import arb,ctx,__version__,__FLINT_VERSION__
from fractions import Fraction
ctx.prec=128
a=arb(7).log()/arb(7).sqrt()
b=a/a.tanh()
d=arb(1)/5000
bound=b/d-4
assert d<=arb(1)/1000
assert b>arb(1174)/1000
assert bound>arb(5866)
# Elementary rational comparison for the uniform additive error.
D=Fraction(1,1000)
assert Fraction(7,4)+1/(1-D/2)<4
assert 3/(1-D/2)+Fraction(1,2)<4
print('python-flint',__version__,'FLINT',__FLINT_VERSION__,'precision',ctx.prec)
print('a =',a)
print('a coth(a) =',b)
print('d = 1/5000; normalized bound =',bound)
print('PASS: exact rational overhead <4; rigorous interval bound >5866.')
