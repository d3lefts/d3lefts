#!/usr/bin/env python3
"""Independent second check of Lemma (1'), written separately from lemma81.py.

Differences from lemma81.py: mpmath interval arithmetic (mpmath.iv) instead of Arb; c1, c2 built by
depth-first search over primes in exact Fractions (no factoring); a different cell grid (M per octave,
default 240); every float product is rounded upward with nextafter and every float sum is a correctly
rounded math.fsum rounded upward again, so all float results are upper bounds of exact sums of upper bounds.
Also checks the Dirichlet identity c = c1 * c2 against Gu's Euler factor exactly for k <= KID, and
Gu's inclusion-exclusion identity for E at sample points.
Usage: lemma81_check.py [M] [J] [Q] [claim_6000] [claim_12000]
"""
import sys, math, time, json
from fractions import Fraction as F
import numpy as np
from mpmath import iv
iv.prec = 192
a = sys.argv[1:]
M  = int(a[0]) if len(a) > 0 else 240
JM = int(a[1]) if len(a) > 1 else 10**6
QM = int(a[2]) if len(a) > 2 else 10**6
CLAIM = {6000: F(a[3]) if len(a) > 3 else F(19, 100), 12000: F(a[4]) if len(a) > 4 else F(179, 1000)}
PE = 3*10**6
t0 = time.time()

def fup(v):
    """float >= v for an iv interval, a Fraction or an int"""
    if isinstance(v, (F, int)):
        f = float(v)
        while F(f) < v: f = math.nextafter(f, math.inf)
        return f
    f = float(v.b)
    while iv.mpf(f) < v.b: f = math.nextafter(f, math.inf)
    return math.nextafter(f, math.inf)
def sum_up(arr):  # arr: nonnegative float upper bounds
    return math.nextafter(math.fsum(arr), math.inf)
def dot_up(u, v):
    return sum_up(np.nextafter(u*v, np.inf))

I = iv.mpf
LN2 = iv.log(2)
D = I(8)/35
A = sum(iv.log(p)/(p-1) for p in (2, 3, 5, 7))
BLO = (I(5)/16)/(I(1320324)/10**6)
def x2(e):
    return iv.exp(I(e)/M*LN2)

# ---- Gu's identity E(x) = sum_{j|105} mu(j) E2(jx)/j, E2(y) = (1/2)log((y/2)coth(y/2)); E2 >= 0, increasing
POS, NEG = (1, 15, 21, 35), (3, 5, 7, 105)
def E2(y):
    s = y/2; e = iv.exp(-2*s)
    return iv.log(s*(1+e)/(1-e))/2
def cell_bound(g):
    lo, hi = x2(g), x2(g+1)
    if g < -12*M:   # x < 2^-12 : |E| <= 8 x^2  (Gu (2))
        return fup(8*hi*hi)
    if g >= 12*M:   # x >= 2^12: E = S + D(log x - A),  0 < S <= 2e^-x
        return fup(D*(iv.log(hi)-A) + 2*iv.exp(-lo))
    P0 = sum(E2(j*lo)/j for j in POS); P1 = sum(E2(j*hi)/j for j in POS)
    N0 = sum(E2(j*lo)/j for j in NEG); N1 = sum(E2(j*hi)/j for j in NEG)
    return max(fup(abs(P0-N1)), fup(abs(P1-N0)))

def Edirect(x, N):
    s = iv.mpf(0)
    for n in range(1, N):
        if math.gcd(n, 210) == 1: s += iv.exp(-n*x)/n
    return s + D*(iv.log(x) - A)    # tail e^{-Nx}/(1-e^{-x}) added below
for xs in ('0.05', '0.7', '3', '20'):
    x = I(xs); N = int(80/float(xs)) + 10
    Ei = sum(E2(j*x)/j for j in POS) - sum(E2(j*x)/j for j in NEG)
    tail = iv.exp(-N*x)/(1-iv.exp(-x))
    Ed = Edirect(x, N) + I([0, 1])*tail
    assert Ei.overlap(Ed) if hasattr(Ei, 'overlap') else (Ei.a <= Ed.b and Ed.a <= Ei.b), xs
print("E identity ok", round(time.time()-t0, 1), flush=True)

# ---- primes
s = np.ones(PE+1, bool); s[:2] = False
for i in range(2, int(PE**.5)+1):
    if s[i]: s[i*i::i] = False
PR = [int(p) for p in np.nonzero(s)[0]]
P7 = [p for p in PR if p > 7]

# ---- c1 by DFS: n = prod p^(odd e), c1(n) = prod 2/(p(p-2))^((e+1)/2);  c2(q^2) = prod 1/(p(p-2)), q squarefree
def dfs_c1(limit):
    out = [(1, F(1))]
    def rec(start, n, val):
        for idx in range(start, len(P7)):
            p = P7[idx]
            if n*p > limit: break
            mm = p*(p-2); pk = p; v = val*F(2, mm)
            while n*pk <= limit:
                out.append((n*pk, v)); rec(idx+1, n*pk, v)
                pk *= p*p; v /= mm
    rec(0, 1, F(1)); return out
def dfs_c2(limit):           # returns (q, |c2(q^2)|, mu(q))
    out = [(1, F(1), 1)]
    def rec(start, n, val, mu):
        for idx in range(start, len(P7)):
            p = P7[idx]
            if n*p > limit: break
            v = val/(p*(p-2)); out.append((n*p, v, -mu)); rec(idx+1, n*p, v, -mu)
    rec(0, 1, F(1), 1); return out
sys.setrecursionlimit(10000)
C1 = dfs_c1(JM); C2 = dfs_c2(QM)
import os
if os.environ.get("LEMMA_NC") == "c1":      # negative control: plant a wrong c1(11)
    C1 = [(n, v/2 if n == 11 else v) for n, v in C1]
print("c1, c2 terms", len(C1), len(C2), round(time.time()-t0, 1), flush=True)

# ---- identity c = c1 * c2 exactly for k <= KID (c from Gu's Euler factor 1 + (2X - X^2)/(p(p-2)))
KID = 20000
c_gu = {1: F(1)}
for p in [q for q in P7 if q <= KID]:
    new = dict(c_gu)
    for n, v in c_gu.items():
        if n*p <= KID: new[n*p] = new.get(n*p, 0) + v*F(2, p*(p-2))
        if n*p*p <= KID: new[n*p*p] = new.get(n*p*p, 0) - v*F(1, p*(p-2))
    c_gu = new
conv = {}
c1s = {n: v for n, v in C1 if n <= KID}
for q, w, mu in C2:
    if q*q > KID: continue
    for n, v in c1s.items():
        if n*q*q <= KID: conv[n*q*q] = conv.get(n*q*q, 0) + v*w*mu
assert {k: v for k, v in conv.items() if v} == {k: v for k, v in c_gu.items() if v}, "c != c1*c2"
print("c = c1*c2 checked for k <=", KID, round(time.time()-t0, 1), flush=True)

def cellidx(n):          # f with 2^(f/M) <= n < 2^((f+1)/M)
    return (n**M).bit_length() - 1
Wj = {}
for n, v in C1: f = cellidx(n); Wj[f] = Wj.get(f, F(0)) + v
Wq = {}
for q, v, _ in C2: h = cellidx(q*q); Wq[h] = Wq.get(h, F(0)) + v

# ---- Euler products (upper bounds) with Rosser-Schoenfeld tails
RS = I('1.25506')
def ptail(sx):   # sum_{p>PE} p^-sx <= RS sx PE^(1-sx)/((sx-1) log PE)
    return RS*sx*I(PE)**(1-sx)/((sx-1)*iv.log(PE))
def eprod(term, coef, sx):
    lg = I(0)
    for p in P7: lg += iv.log(1 + term(p))
    return iv.exp(lg + coef*ptail(sx))
sh, sa, sb = I(1)/2, I(4)/5, I(3)/10
def M1(sig):
    return eprod(lambda p: 2*iv.mpf(p)**sig/(p*(p-2) - iv.mpf(p)**(2*sig)),
                 2/(1 - I(2)/PE - I(PE)**(2*sig-2)), 2-sig)
m1h, m1a, m1b = M1(sh), M1(sa), M1(sb)
TJ = m1h - sum(I(v.numerator)/v.denominator*iv.sqrt(n) for n, v in C1)
CPE = 1/(1 - I(2)/PE)
Mg  = eprod(lambda p: I(2)/(p*(p-2)), 2*CPE, I(2))
Mgp = eprod(lambda p: 2/((p-2)*iv.sqrt(p)), 2*CPE, I(3)/2)
c0 = max(F(sum(1 for k in range(1, n+1) if math.gcd(k, 210) == 1)) - F(8, 35)*n for n in range(210))
LAM = D*Mg + I(c0.numerator)/c0.denominator*Mgp/iv.sqrt(QM)
print("M1", m1h, "TJ", TJ.b, "lambda", LAM.b, round(time.time()-t0, 1), flush=True)

KMAX = 40*M
ILO = cellidx(6000)
HMAX, FMAX = max(Wq), max(Wj)
KMIN = ILO - HMAX - 2
GLO, GHI = -KMAX - 2, FMAX - KMIN + 2
cb = np.array([cell_bound(g) for g in range(GLO, GHI+1)])
print("cells", len(cb), round(time.time()-t0, 1), flush=True)

def alpha(sig):
    c = [fup(8*x2(-12*M)**(2-sig))]
    for g in range(-12*M, 12*M):
        c.append(fup(I(cb[g-GLO])/x2(g)**sig))
    xb = x2(12*M)
    assert (iv.log(xb) - A).a > (1/sig).b          # (log x - A) x^-sig decreasing beyond 2^12
    c.append(fup((D*(iv.log(xb)-A) + 2*iv.exp(-xb))/xb**sig))
    return I(max(c))
alh, ala, alb = alpha(sh), alpha(sa), alpha(sb)
ba, bb = ala*m1a, alb*m1b

fs = np.array(sorted(Wj)); wf = np.array([fup(Wj[f]) for f in fs])
pair = np.maximum(cb[:-1], cb[1:])      # pair[g-GLO-1] = max(cb[g-1], cb[g])
jt = fup(alh*TJ)
eh = np.empty(KMAX - KMIN + 1)
for k in range(KMIN, KMAX+1):
    v = dot_up(wf, pair[fs - k - GLO - 1])
    eh[k-KMIN] = sum_up([v, fup(jt*x2(-k)**sh)])
print("ehat", round(time.time()-t0, 1), flush=True)

QI = I(QM)
def qtail(za):
    A_ = ba*za**(-sa); B_ = bb*za**(-sb)
    ts = (B_/A_)**(1/(2*(sa-sb)))
    if ts.b <= QI.a:
        integ = B_*QI**(2*sb-1)/(1-2*sb); phq = B_*QI**(2*sb-2)
    elif ts.a >= QI.b:
        integ = A_*(ts**(2*sa-1) - QI**(2*sa-1))/(2*sa-1) + B_*ts**(2*sb-1)/(1-2*sb); phq = A_*QI**(2*sa-2)
    else:
        raise RuntimeError("crossover straddles Q")
    return fup(LAM*(QI*phq + integ))
hs = np.array(sorted(Wq)); wh = np.array([fup(Wq[h]) for h in hs])
kap = {}
for i in range(ILO, KMAX):
    e = np.maximum(eh[i-hs-1-KMIN], eh[i-hs-KMIN])
    tot = sum_up([dot_up(wh, e), qtail(x2(i))])
    kap[i] = fup(I(tot)*x2(i+1)**(I(2)/5)/BLO)
Z2 = x2(KMAX)
SAq = I(0)
for q, v, _ in C2: SAq += I(v.numerator)/v.denominator*iv.mpf(q)**(2*sa)
ss = (bb/ba)**(1/(2*(sa-sb)))
Ifull = ba*ss**(2*sa-1)/(2*sa-1) + bb*ss**(2*sb-1)/(1-2*sb)
kinf = fup(Z2**(I(2)/5)/BLO*(ba*Z2**(-sa)*SAq + LAM*(QI*ba*Z2**(-sa)*QI**(2*sa-2) + Z2**(-sh)*Ifull)))
out = {"M": M, "J": JM, "Q": QM, "PE": PE, "kappa_inf": kinf}
ok = True
for z, cl in CLAIM.items():
    i0 = cellidx(z)
    km = max(max(v for i, v in kap.items() if i >= i0), kinf)
    out[f"kappa(z>={z})"] = km
    out[f"claim(z>={z})"] = str(cl)
    ok &= F(km) <= cl
out["seconds"] = round(time.time()-t0, 1)
out["status"] = "PASS" if ok else "FAIL"
print(json.dumps(out, indent=1))
sys.exit(0 if ok else 1)
