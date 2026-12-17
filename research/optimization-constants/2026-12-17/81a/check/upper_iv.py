#!/usr/bin/env python3
"""Second, independent evaluation of the 81a upper bound in mpmath interval arithmetic.

Structure follows Gu's upper_bounds.py (FireflySentinel/optimization-constants-llm-experiment @ e0d28fe,
brun-constant/, MIT): main term, first factor, second factor J1..J6, zeros, total.  Gu's hand-rounded
decimals are replaced by interval enclosures computed from the parameters (t, a, B0) and the Lemma (1')
constants, as in [Tir2026-81a].  No code is shared with verify_c81a.py.
Usage: upper_iv.py t a B0 kappa1 kappa2 zmin1 zmin2 target
"""
import sys
from math import comb, factorial
from mpmath import iv
import mpmath
def lo(v): return mpmath.mpf(v.a._mpi_[0])
def hi(v): return mpmath.mpf(v.b._mpi_[1])
iv.prec = 256
I = iv.mpf
def R(s):                       # exact rational -> interval
    if '/' in s: n, d = s.split('/'); return I(int(n))/int(d)
    return I(s)
t, a, B0, K1, K2, ZM1, ZM2, TARGET = [R(s) for s in sys.argv[1:9]]

class Poly(dict):
    def __add__(s, o):
        r = Poly(s)
        for k, v in poly(o).items(): r[k] = r.get(k, I(0)) + v
        return r
    __radd__ = __add__
    def __neg__(s): return Poly({k: -v for k, v in s.items()})
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        r = Poly()
        for (i, j), v in s.items():
            for (k, l), w in poly(o).items():
                r[(i+k, j+l)] = r.get((i+k, j+l), I(0)) + v*w
        return r
    __rmul__ = __mul__
    def __pow__(s, n): return s*(s**(n-1)) if n else poly(1)
def poly(v): return v if isinstance(v, Poly) else Poly({(0, 0): v if isinstance(v, type(I(0))) else I(v)})
def pos(v, what):
    if not lo(v) > 0: raise SystemExit(f"FAIL: {what}")

# ---- fixed inputs (Gu): V, h, B_rem, C, delta, D
V, h = R('43399/1000'), R('35/100')
BREM = R('184158884967281558953693/100000000000000000000000')
C, delta, D = R('1320324/1000000'), R('5/16'), R('8/35')
F0 = 16*(C/delta)**2
A = sum(iv.log(p)/(p-1) for p in (2, 3, 5, 7))
eta = 4*(A + iv.log(t))
z0 = t*iv.exp(V/4)
pos(z0 - ZM1, "z0 >= zmin1"); pos(z0/2 - ZM2, "z0/2 >= zmin2")
pos(1/t - 4 + I('1e-30'), "1/t >= 4")
# shift c: largest multiple of 1e-6 with V(V+eta)^2 >= (V+c)^3, then the cubic check for all v >= V
cc = iv.exp(iv.log(V*(V+eta)**2)/3) - V
c = I(int(mpmath.floor(lo(cc)*10**6)))/10**6
q2, q1 = 2*eta - 3*c, eta**2 - 3*c**2
pos(V*(V+eta)**2 - (V+c)**3 + I('1e-60'), "cubic at V"); pos(q2, "cubic q2"); pos(2*q2*V + q1, "cubic slope")
U = V + c
errG  = K1*z0**(-I(2)/5)
errG2 = 4*K2*(z0/2)**(-I(2)/5)
den = 1 - 4*(errG + I('0.0001'))/(V + eta)
pos(den, "eps denominator")
epsx = 1/den**2 - 1
eps = I(int(mpmath.floor(hi(epsx)*10**8)) + 1)/10**8
pos(eps - epsx, "eps rounding")
shiftG = c + 4*iv.log(2) - eta
pos(shiftG, "shift_G > 0"); pos(U + h - shiftG, "U + h - shift_G > 0")

def exp_integral(j):
    s = I(10)/U
    return 10/U**j*(1/(1 + j*s) + j*s*s/(1 + j*s)**2)
pole = 8*C*(1/U - shiftG/(2*U**2) - h/2*(U + h - shiftG)/(U + h)**3
            + eps*exp_integral(2) + errG2*(1 + eps)*exp_integral(3))

# ---- first factor
M = B0*z0
l0 = c + 4*iv.log(M/(2*t))
pos(l0 - 8, "l0 > 8")
zp = I(1)/4 + a/2
# psi(zp) = psi(zp+10) - sum_{k<10} 1/(zp+k),  psi(w) < log w - 1/(2w)  (w > 0)
w = zp + 10
psi_hi = iv.log(w) - 1/(2*w) - sum(1/(zp + k) for k in range(10))
k0 = c/2 - 2*iv.log(t) - R('2401/1000') + iv.log(iv.pi) - psi_hi
k0 = I(k0.a)                     # any 0 < k0 below the true margin is admissible; take the lower end
pos(k0, "k0 > 0"); pos(l0 - 3*k0, "l0 > 3 k0"); pos(R('1/2') - k0/l0, "1/2 - k0/l0 > 0")
sig = R('1/2') + a
diag = (1/sig + 1/(sig - 1))/2
first = (D**2*(1/(8*l0) - k0/(8*l0**2) - (1 - 2*k0/l0)/(2*(l0 + 4)**2))
         + (16*D/M + 64/M**2)*(R('1/2') - k0/l0)/l0**2
         + (D/(2*M) + 8/M**2)*diag/l0**3)/(2*a)
# Nakul's verifier evaluates first with l0_lo/l0_hi endpoints; with intervals the same quantity is enclosed.

# ---- second factor
x = Poly({(1, 0): I(1)}); y = Poly({(0, 1): I(1)})
ah = a - R('1/2')
rho_min = -3/U - eps/10
rho_pmax = 3/U**2 + eps/100
pos(ah + rho_min, "H_m >= 0")
pos(R('52/100') - R('1/2') - R('7/10')/U + I('1e-60'), "Eq (22)")
qsh = 2 + c/2 - 2*iv.log(t) - R('2067/1000')
pos(qsh, "q_shift > 0"); pos(R('1/2') - qsh/(U + h), "Q_r > 0")
pos(1 - 6*(2 - B0)/(U + h), "P_r > 0")
def moment(p):
    tot = I(0)
    for (i, j), cf in p.items():
        if j == 1: raise SystemExit("not integrable")
        sc = I(1) if j == 0 else 1/((j - 1)*U**(j - 1))
        tot += cf*I(factorial(i + 1))/2**(i + 2)*sc
    return tot
def prime_moment(p):
    def b(i):
        v = R('284/100')
        if i:
            for k in range(i + 1): v *= k + R('1/3')
        return v
    def m(j): return sum(comb(j, i)*b(i)*b(j - i) for i in range(j + 1))
    return sum(cf*m(i) for (i, j), cf in p.items())
P = x**2*(1 + (6*x - 12)*y)
Pd = ((x + B0)**2 - x**2)*(1 + x*(6/U)) + (x + B0)**2*(6*B0/U)
Pr = (x + B0)**2*(poly(1 - 6*(2 - B0)/(U + h)) + x*(6/U))
Pmax = (x + B0)**2*(1 + x*(6/U))
G = poly(R('1/2')) + (x - qsh)*y
Gr = poly(R('1/2') - qsh/(U + h)) + x*(1/U)
H = poly(ah) + x*R('1/4')
r0 = abs(-ah/2); rm = abs((rho_min - R('1/2'))*(ah + rho_min))
j0 = iv.mpf([0, max(r0.b, rm.b)]) + rho_pmax
j0 = I(j0.b)
xc0 = ah/4 - R('3/16'); xcm = xc0 + rho_min/2
j1 = I(max(abs(xc0).b, abs(xcm).b))
J = poly(j0) + x*j1 + x**2*R('1/16')
unim = (1 + 2*R('16/3')/(D*z0))**2
fac = D**2*t**4*(1 + eps)**2*unim
bulk = fac*moment(y**2*P*G*(H - 3*y)**2)
shift = fac*4/U**2*moment(Pd*(poly(R('1/2')) + x*(1/U))*H**2)
rsh = ah - 3/(U + h); rsh = I(max(rsh.b, 0))
ramp = fac/U**2*moment(Pr*Gr*(poly(R('6/5')/h + rsh) + x*R('1/4')))
rp = I(max(abs(a - 1).b, abs(a - 1 + 2*rho_min).b))
arch = fac*R('12/1000')*moment(Pmax*((poly(24/h**3) + (poly(rp) + x*R('1/2'))**2*(4*R('6/5')/h))*(1/U**3) + 2*J**2*(1/U**2)))
hmc = ah + 1/(4*iv.e)
arith = 4*R('52/100')*hmc*(1 + eps)**2*t**4*R('152/100')*z0**(-I(4)/3)/U*prime_moment(Pmax*(1 + 3*H))
cps = sum((cf*factorial(i) for (i, j), cf in Pmax.items()), I(0))
Cpole = (R('1/2') + 1/z0)*cps
triv = (a*a - R('1/4'))/4*(1 + eps)**2*t**4/U**2*4*Cpole/z0
second = bulk + shift + ramp + arch + arith + triv
zeros = iv.sqrt((8*delta*F0)**2*first*second)
upper = BREM + pole + zeros
def s(v): return f"[{mpmath.nstr(lo(v), 15)}, {mpmath.nstr(hi(v), 15)}]"
for n, v in [("c", c), ("U", U), ("eps", eps), ("pole", pole), ("first", first), ("second", second),
             ("zeros", zeros), ("upper", upper)]:
    print(n, s(v))
if hi(upper) < lo(TARGET):
    print("PASS: upper bound <", sys.argv[8]); sys.exit(0)
print("FAIL: upper bound not below", sys.argv[8]); sys.exit(1)
