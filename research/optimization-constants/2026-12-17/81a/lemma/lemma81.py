#!/usr/bin/env python3
"""Rigorous bound for Lemma (1'):  |G(z)/b - log z - A| <= kappa(Z) z^{-2/5}  for z >= Z.

Factorisation c = c1 * c2 (Dirichlet convolution) of Gu's coefficients c(k):
  c1 multiplicative on n coprime to 210: c1(p^(2j+1)) = 2/m^(j+1), c1(p^(2j)) = 0 (j>=1), m = p(p-2)
  c2(q^2) = mu(q)/prod_{p|q} m_p  (q squarefree, coprime to 210), c2 = 0 elsewhere.
  err(z) := G(z) - b(log z + A) = sum_k c(k) E(k/z) = sum_q c2(q^2) e1(z/q^2),
  e1(y) = sum_j c1(j) E(j/y).
We bound |err(z)| <= sum_q |c2(q^2)| sum_j c1(j) |E(j/q^2 z^-1)| on dyadic-root cells.
Interval arithmetic: python-flint (arb).  Large nonnegative convolutions are done in
float64 on upward-rounded inputs, then inflated by a factor (1+1e-9) that dominates
the worst-case rounding error gamma_n = n u/(1-n u) for n < 10^4 terms.
"""
import sys, math, json, time
import numpy as np
from flint import arb, fmpq, ctx
ctx.prec = 160

M    = int(sys.argv[1]) if len(sys.argv) > 1 else 256      # cells per octave
JM   = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6     # explicit j range for c1
QM   = int(sys.argv[3]) if len(sys.argv) > 3 else 10**6     # explicit q range for c2
PE   = 10**7      # Euler products explicit up to PE
FLO, FHI = -12*M, 12*M   # x-cells handled by the E2 enclosure: 2^-12 <= x <= 2^12
Z2_EXP = 40               # cells for 2^(i/M) up to 2^40; beyond, a closed form
ZMIN = [6000, 12000]      # report kappa for z >= these
from fractions import Fraction
CLAIM = {6000: Fraction(sys.argv[4]) if len(sys.argv) > 4 else Fraction(19, 100),
         12000: Fraction(sys.argv[5]) if len(sys.argv) > 5 else Fraction(179, 1000)}
SA, SB, SH = arb(4)/5, arb(3)/10, arb(1)/2
RS = arb('1.25506')       # Rosser-Schoenfeld: pi(x) < 1.25506 x/log x (x>1)
INFL = 1 + 1e-9

def up(a):
    """float >= every point of arb a"""
    u = a.upper(); f = float(u)
    while arb(f) < u: f = math.nextafter(f, math.inf)
    return math.nextafter(f, math.inf)

LN2 = arb(2).log()
D = arb(8)/35
A = sum(arb(p).log()/(p-1) for p in (2,3,5,7))
B_LO = (arb(5)/16)/(arb(1320324)/10**6)          # b = delta/C, C < 1.320324 (Platt-Trudgian)
def p2(e):  # 2^(e/M) as arb
    return (arb(e)/M*LN2).exp()

# ---- E2 enclosure.  E(x) = sum_{j|105} mu(j) E2(jx)/j,  E2(y) = (1/2) log((y/2) coth(y/2)) >= 0 increasing
DIV = [(j, (-1)**sum(1 for p in (3,5,7) if j % p == 0)) for j in (1,3,5,7,15,21,35,105)]
def E2(y):
    s = y/2
    return (s*s.coth()).log()/2
def Eparts(x):
    pos = sum(E2(j*x)/j for j, mu in DIV if mu == 1)
    neg = sum(E2(j*x)/j for j, mu in DIV if mu == -1)
    return pos, neg

def cm_arb(f):
    """arb upper bound for max |E(x)| over the cell x in [2^(f/M), 2^((f+1)/M)]"""
    x0, x1 = p2(f), p2(f+1)
    if f < FLO:                       # Gu's (2): |E(x)| <= 8x^2
        return 8*x1*x1
    if f >= FHI:                      # E(x) = S(x) + D(log x - A), 0 < S(x) <= 2 e^-x  (x >= 1)
        return D*(x1.log() - A) + 2*(-x0).exp()
    p0, n0 = Eparts(x0); p1, n1 = Eparts(x1)
    lo, hi = p0 - n1, p1 - n0
    return arb(max(up(abs(lo)), up(abs(hi))))

t0 = time.time()
# ---------------- primes, Euler products
def sieve(n):
    s = np.ones(n+1, bool); s[:2] = False
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]
PR = [int(p) for p in sieve(PE) if p > 7]
def primetail(s):           # sum_{p>PE} p^-s <= RS s PE^(1-s)/((s-1) log PE),  s>1
    return RS*s*arb(PE)**(1-s)/((s-1)*arb(PE).log())
CP = 1/(1 - arb(2)/PE)
def euler_upper(term, tailcoef, tails):
    """prod_{7<p<=PE}(1+term(p)) * exp(tailcoef * primetail(tails))"""
    lg = arb(0)
    for p in PR: lg += term(p).log1p()
    return (lg + tailcoef*primetail(tails)).exp()
def M1(sig):   # sum_j c1(j) j^sig
    return euler_upper(lambda p: 2*arb(p)**sig/(p*(p-2) - arb(p)**(2*sig)),
                       2/(1 - arb(2)/PE - arb(PE)**(2*sig-2)), 2-sig)
# faster Euler products with numpy logs + rigorous slack is avoided; arb loop is fine
print("sieve", round(time.time()-t0,1), flush=True)

# ---------------- c1 and c2 tables
def spf_table(n):
    spf = np.zeros(n+1, np.int64)
    for p in sieve(n)[::-1]: spf[p::p] = p
    return spf
SPF = spf_table(max(JM, QM))
def factor(n):
    out = {}
    while n > 1:
        p = int(SPF[n]); out[p] = out.get(p, 0) + 1; n //= p
    return out
c1 = {}
for j in range(1, JM+1):
    fa = factor(j)
    if any(p <= 7 or e % 2 == 0 for p, e in fa.items()): continue
    num, den = 1, 1
    for p, e in fa.items(): num *= 2; den *= (p*(p-2))**((e+1)//2)
    c1[j] = fmpq(num, den)
c2 = {}
for q in range(1, QM+1):
    fa = factor(q)
    if any(p <= 7 or e > 1 for p, e in fa.items()): continue
    den = 1
    for p in fa: den *= p*(p-2)
    c2[q] = fmpq(1, den)
print("tables", len(c1), len(c2), round(time.time()-t0,1), flush=True)

def fidx(n):   # largest f with 2^f <= n^M  (n^M >= 1),  i.e. 2^(f/M) <= n < 2^((f+1)/M)
    return (n**M).bit_length() - 1
W = {}
for j, c in c1.items():
    f = fidx(j); W[f] = W.get(f, arb(0)) + arb(c)
WQ = {}
for q, c in c2.items():
    h = fidx(q*q); WQ[h] = WQ.get(h, arb(0)) + arb(c)
fmaxj, hmax = max(W), max(WQ)

# ---------------- constants
m1h = M1(SH); m1a = M1(SA); m1b = M1(SB)
print("M1(1/2,4/5,3/10)", m1h, m1a, m1b, round(time.time()-t0,1), flush=True)
TJ = m1h - sum(arb(c)*arb(j).sqrt() for j, c in c1.items())
Mg  = euler_upper(lambda p: arb(2)/(p*(p-2)), 2*CP, arb(2))
Mgp = euler_upper(lambda p: 2/((p-2)*arb(p).sqrt()), 2*CP, arb(3)/2)
cnt = 0; c0 = arb(0)
for n in range(0, 211):
    if n > 0 and math.gcd(n, 210) == 1: cnt += 1
    c0 = arb(max(up(c0), up(cnt - D*n)))
LAM = D*Mg + c0*Mgp/arb(QM).sqrt()
print("TJ", TJ, "Mg", Mg, "Mg'", Mgp, "c0", c0, "lambda", LAM, flush=True)

# ---------------- E majorant cells over all needed f-k
KMAX = Z2_EXP*M
KMIN = min(int(math.floor(M*math.log2(z))) for z in ZMIN) - hmax - 2
GLO, GHI = -KMAX - 2, fmaxj - KMIN + 2
cmf = {}
for g in range(GLO, GHI+1): cmf[g] = cm_arb(g)
def alpha(sig):
    vals = [8*p2(FLO)**(2-sig)]                                   # x <= 2^(FLO/M)
    vals += [cmf[g]/p2(g)**sig for g in range(FLO, FHI)]          # middle cells
    xb = p2(FHI); vals.append((D*(xb.log()-A) + 2*(-xb).exp())/xb**sig)  # x >= 2^12, decreasing
    return arb(max(up(v) for v in vals))
# check the decreasing claim for x>=2^12: log x - A > 1/sig for sig in {1/2,4/5,3/10}
assert up(1/SB) < float((p2(FHI).log()-A).lower())
al_h, al_a, al_b = alpha(SH), alpha(SA), alpha(SB)
be_a, be_b = al_a*m1a, al_b*m1b
print("alpha(1/2,4/5,3/10)", al_h, al_a, al_b, "beta_a,b", be_a, be_b, round(time.time()-t0,1), flush=True)

# ---------------- e-hat on y-cells k in [KMIN, KMAX]
cmu = np.array([up(cmf[g]) for g in range(GLO, GHI+1)])
Mxa = np.maximum(cmu[:-1], cmu[1:])          # Mxa[g-GLO-1] = max(cm[g-1], cm[g])
fs = np.array(sorted(W)); Wf = np.array([up(W[f]) for f in fs])
tj_coef = up(al_h*TJ)
ehat_a = np.zeros(KMAX - KMIN + 2)            # ehat_a[k-KMIN]
for k in range(KMIN, KMAX+1):
    v = float(np.dot(Wf, Mxa[fs - k - GLO - 1])) * INFL
    v += tj_coef * up(p2(-k)**SH) # y^-1/2 <= 2^(-k/(2M))
    ehat_a[k-KMIN] = v * INFL
ehat = None
print("ehat done", round(time.time()-t0,1), flush=True)

# ---------------- q-tail
QA = arb(QM)
def qtail(za):
    a = be_a*za**(-SA); bb = be_b*za**(-SB)
    ts = (bb/a)**(1/(2*(SA-SB)))
    if ts.upper() <= QA.lower():
        integ = bb*QA**(2*SB-1)/(1-2*SB); phiQ = bb*QA**(2*SB-2)
    else:
        assert ts.lower() >= QA.upper()
        integ = a*(ts**(2*SA-1) - QA**(2*SA-1))/(2*SA-1) + bb*ts**(2*SB-1)/(1-2*SB)
        phiQ = a*QA**(2*SA-2)
    return LAM*(QA*phiQ + integ)

hs = np.array(sorted(WQ)); Wh = np.array([up(WQ[h]) for h in hs])
ILO = min(int(math.floor(M*math.log2(z))) for z in ZMIN)
kap = {}
assert ILO - hmax - 1 >= KMIN
for i in range(ILO, KMAX):
    e = np.maximum(ehat_a[i-hs-1-KMIN], ehat_a[i-hs-KMIN])
    head = float(np.dot(Wh, e)) * INFL
    tot = (head + up(qtail(p2(i)))) * INFL
    kap[i] = up(arb(tot) * p2(i+1)**(arb(2)/5) / B_LO) * INFL
# ---------------- final cell z >= Z2 = 2^40 (every term times z^(2/5) is decreasing in z)
Z2 = p2(KMAX)
SAq = sum(arb(c)*arb(q)**(2*SA) for q, c in c2.items())
# I_full = int_0^inf min(be_a s^(2SA-2), be_b s^(2SB-2)) ds
ss = (be_b/be_a)**(1/(2*(SA-SB)))
Ifull = be_a*ss**(2*SA-1)/(2*SA-1) + be_b*ss**(2*SB-1)/(1-2*SB)
kinf = Z2**(arb(2)/5)/B_LO*(be_a*Z2**(-SA)*SAq + LAM*(QA*be_a*Z2**(-SA)*QA**(2*SA-2) + Z2**(-SH)*Ifull))
kinf = up(kinf)
res = {"M": M, "JM": JM, "QM": QM, "PE": PE, "kappa_inf(z>=2^40)": kinf}
for z in ZMIN:
    i0 = int(math.floor(M*math.log2(z)))
    assert 2**(i0/M) <= z * (1 + 1e-12) and up(p2(i0)) <= z + 1e-9
    km = max(max(v for i, v in kap.items() if i >= i0), kinf)
    res[f"kappa(z>={z})"] = km
    imax = max((v, i) for i, v in kap.items() if i >= i0)[1]
    res[f"argmax_z(z>={z})"] = 2**(imax/M)
for zz in [6000, 6183, 12000, 12366, 1e5, 1e6, 1e8, 1e10, 1e12]:
    i = int(math.floor(M*math.log2(zz)))
    if i in kap: res[f"cell kappa at {zz:g}"] = kap[i]
ok = all(Fraction(res[f"kappa(z>={z})"]) <= CLAIM[z] for z in ZMIN)
for z in ZMIN: res[f"claim(z>={z})"] = str(CLAIM[z])
res["seconds"] = round(time.time()-t0, 1)
res["status"] = "PASS" if ok else "FAIL"
print(json.dumps(res, indent=1))
sys.exit(0 if ok else 1)
