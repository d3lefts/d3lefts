"""Controls for a prescribed classical state, using independent Weyl differentiation.

These test the first-order signs in the linear-smearing subalgebra. A finite
point oscillator does not model the partial-diagonal ideal of the field theory.
"""
from itertools import product
from sympy import I, Rational, symbols, diff, factorial, expand, Poly, conjugate

x, p, h = symbols("x p h", real=True)
point = {x:0,p:0}
delta = Rational(1,10)


def star(a,b):
    # Weyl product on two linear smearings with unit symplectic pairing.
    cap = min(Poly(a,x,p).total_degree(),Poly(b,x,p).total_degree())
    ans = 0
    for j in range(cap+1):
        for k in range(j+1):
            ans += ((I*h/2)**j * (-1)**k / (factorial(k)*factorial(j-k))
                    * diff(a,x,j-k,p,k) * diff(b,p,j-k,x,k))
    return expand(ans)


def leading(f):
    return Poly(f,h).terms()[-1]


def avg(f):
    # Normalized box average on [-delta,delta]^2 by exact monomial moments.
    return sum(z*delta**(a+b)/((a+1)*(b+1))
               for (a,b),z in Poly(f,x,p).terms() if a%2==0 and b%2==0)


def lift(f,correct=True):
    corr = (diff(f,x,2)+diff(f,p,2))/2 if correct else 0
    return expand(((1-h)*f+h*corr).subs(point)+h*avg(f))


f = x+I*p
s = star(conjugate(f),f)
assert s == x*x+p*p-h
assert leading(lift(s,False)) == ((1,), -1+2*delta**2/3)
assert leading(lift(s)) == ((1,), 1+2*delta**2/3)
assert leading(lift(star(f,conjugate(f)))) == ((1,), 3+2*delta**2/3)
print("PASS exact first-order control, uncorrected -149/150, corrected 151/150, reverse 451/150")
# Adversarial cross terms with B_(k+1) and a nonconstant positive insertion.
for e in (1,2+x+p**2):
    for u,v in product((-2,-1,0,1,2),repeat=2):
        b = u*x+I*v*p+x*p+h*(20-31*I+x)
        square = star(star(conjugate(b),e),b)
        a = lift(square)
        coeffs = leading(a)
        predicted = (e.subs(point) if e!=1 else 1)*(u*u+v*v-u*v)+avg(square.subs(h,0))
        assert coeffs == ((1,),predicted) and predicted > 0
        if not (u or v):
            assert predicted == avg(square.subs(h,0)) > 0
print("PASS 50 signed tests including positive quadratic insertion and vanishing differential")
# One primitive with zero derivative can give a positive contribution solely
# through the first compact average. In a commutative two-component algebra
# a function supported only on the second component is flat on the first.
def lift_two(F):
    return expand((1-h)*F[0]+h*((1-h*h)*F[0]+h*h*F[1]))
assert lift_two((1,1)) == 1
assert leading(lift_two((0,(1-37*h)**2))) == ((3,),1)
assert leading(lift_two((h**4,(1-37*h)**2))) == ((3,),1)
assert leading(lift_two((h**2,(1-37*h)**2))) == ((2,),1)
print("PASS later component and earlier-order comparisons")
