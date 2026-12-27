#!/usr/bin/env python3
"""Checks of the structural theorems: determination, closure, entropy, quantum time, calibration, independent sectors, recovery."""
import numpy as np, sympy as sp, itertools, sys
from scipy.linalg import expm, null_space, sqrtm, logm
rng = np.random.default_rng(7); ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + str(info) if info != '' else '')); ok += bool(cond); bad += (not cond)
herm = lambda d: (lambda a: (a + a.conj().T)/2)(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))
def state(d, r=None): a = rng.normal(size=(d, r or d)) + 1j*rng.normal(size=(d, r or d)); a = a@a.conj().T; return a/np.trace(a).real
pauli = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
def kron(*a):
    o = np.eye(1)
    for x in a: o = np.kron(o, x)
    return o

# ---------- determination: ambiguity = 2 dist(A,S) ----------
import cvxpy as cp
d = 4; S = [np.eye(d)] + [herm(d) for _ in range(5)]; A = herm(d); c = cp.Variable(len(S)); D = cp.Problem(cp.Minimize(cp.norm(A - sum(c[i]*S[i] for i in range(len(S))), 2))).solve(solver=cp.SCS, eps=1e-9)
r, s = cp.Variable((d, d), hermitian=True), cp.Variable((d, d), hermitian=True)
amb = cp.Problem(cp.Maximize(cp.real(cp.trace((r - s)@A))), [r >> 0, s >> 0, cp.real(cp.trace(r)) == 1, cp.real(cp.trace(s)) == 1] + [cp.real(cp.trace((r - s)@x)) == 0 for x in S]).solve(solver=cp.SCS, eps=1e-9)
check('largest ambiguity is twice the distance to the record', abs(amb - 2*D) < 1e-5, '%.6f %.6f' % (amb, 2*D))
n = 4; gp = np.zeros(2**n); gp[0] = gp[-1] = 2**-.5; gm = gp.copy(); gm[-1] *= -1; diff = np.outer(gp, gp) - np.outer(gm, gm)
loc = max(abs(np.trace(diff@kron(*[pauli[i] for i in ix]))) for ix in itertools.product(range(4), repeat=n) if sum(i > 0 for i in ix) < n)
check('GHZ phase: invisible to every observable on fewer than all parties, ambiguity 2 on all of them', loc < 1e-12 and abs(np.trace(diff@kron(*[pauli[1]]*n)) - 2) < 1e-12)

# ---------- closure of a finite quantum record ----------
d = 3; H = herm(d); Ls = [rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))]
gen = lambda a: 1j*(H@a - a@H) + sum(L.conj().T@a@L - .5*(L.conj().T@L@a + a@L.conj().T@L) for L in Ls)
vec = lambda a: np.concatenate([a.real.ravel(), a.imag.ravel()]); rank = lambda B: np.linalg.matrix_rank(np.array([vec(b) for b in B]), tol=1e-9)
B = [np.eye(d), herm(d)]; dims = [rank(B)]
while True:
    B = B + [gen(b) for b in B]; k = rank(B)
    if k == dims[-1]: break
    dims.append(k); u, s_, vt = np.linalg.svd(np.array([vec(b) for b in B]), full_matrices=False); B = [(v[:d*d] + 1j*v[d*d:]).reshape(d, d) for v in vt[:k]]
check('a finite record closes after at most d^2 - dim S steps', len(dims) - 1 <= d*d - dims[0], 'dimensions ' + ' '.join(str(int(v)) for v in dims))

# ---------- entropy: closed algebraic records under reversible evolution keep their distinguishability in finite dimension ----------
def rel(a, b): return np.trace(a@(logm(a) - logm(b))).real
ptr = lambda r: np.trace(r.reshape(2, 3, 2, 3), axis1=1, axis2=3)
rho, sig = state(6), state(6); U = np.kron(expm(-1j*herm(2)), expm(-1j*herm(3))); V = expm(-1j*herm(6)*2)
check('closed algebraic record, finite dimension: distinguishability constant', abs(rel(ptr(U@rho@U.conj().T), ptr(U@sig@U.conj().T)) - rel(ptr(rho), ptr(sig))) < 1e-9)
up = max(rel(ptr(W@a@W.conj().T), ptr(W@b@W.conj().T)) - rel(ptr(a), ptr(b)) for W, a, b in [(expm(-1j*herm(6)*2), state(6), state(6)) for _ in range(40)])
check('a record that is not closed can gain distinguishability (witness of missing information)', up > .05, '%.3f' % up)
K = [rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3)) for _ in range(3)]; N_ = sqrtm(np.linalg.inv(sum(k.conj().T@k for k in K))); K = [k@N_ for k in K]; ch = lambda r: sum(k@r@k.conj().T for k in K)
check('closed record evolving by a channel never gains distinguishability', max(rel(ch(a), ch(b)) - rel(a, b) for a, b in [(state(3), state(3)) for _ in range(50)]) < 1e-9)

# ---------- quantum time with several clocks: solutions exist exactly on the largest invariant subspace where the clock energies commute ----------
def common(hs):
    d = hs[0].shape[0]; C = [a@b - b@a for a, b in itertools.combinations(hs, 2)]; R = np.vstack(C)
    while True:
        Q = np.vstack([R] + [R@h for h in hs]); u, s, vt = np.linalg.svd(Q); k = (s > 1e-9).sum()
        if k == np.linalg.matrix_rank(R, tol=1e-9): return vt[k:].conj().T
        R = np.diag(s[:k])@vt[:k]
W = expm(1j*herm(7)); blk = lambda dg, m: W@np.block([[np.diag(dg), np.zeros((3, 4))], [np.zeros((4, 3)), m]])@W.conj().T
hs = [blk(rng.normal(size=3), herm(4)) for _ in range(3)]; K0 = common(hs); check('several clocks: the consistent subspace is found', K0.shape[1] == 3, K0.shape[1])
psi = K0@(rng.normal(size=3) + 0j); out = [expm(-1j*hs[i]*.7)@expm(-1j*hs[j]*.4)@psi - expm(-1j*hs[j]*.4)@expm(-1j*hs[i]*.7)@psi for i, j in ((0, 1), (1, 2))]; phi = W@np.ones(7)
check('inside it the order of the clocks is invisible, outside it is not', max(map(np.linalg.norm, out)) < 1e-10 and np.linalg.norm(expm(-1j*hs[0])@expm(-1j*hs[1])@phi - expm(-1j*hs[1])@expm(-1j*hs[0])@phi) > .1)

# ---------- decoders ----------
dd = rng.normal(size=3); mu = [(np.outer(e, dd) + np.outer(dd, e))/2 for e in np.eye(3)]
check('three boosts: sum of squares 2|d|^2 and decoder', abs(sum((m**2).sum() for m in mu) - 2*dd@dd) < 1e-12 and np.allclose(.5*sum(m@e for m, e in zip(mu, np.eye(3))), dd))
eta = np.diag([-1., 1, 1, 1]); worst = 0; tight = []
for _ in range(3000):
    Q = rng.normal(size=(4, 4)); Q = (Q + Q.T)/2; lam = np.sum(Q*eta)/4; dist = np.sum((Q - lam*eta)**2); v = Q[0, 1:]; M = Q[1:, 1:] + Q[0, 0]*np.eye(3); worst = max(worst, dist - (2*v@v + np.sum(M**2)))
S0 = rng.normal(size=(3, 3)); S0 = (S0 + S0.T)/2; Q = np.zeros((4, 4)); Q[1:, 1:] = S0; Q[0, 0] = -np.trace(S0)/3; lam = np.sum(Q*eta)/4
check('Einstein residual bounded by the disagreement of an observer and three neighbours, constant one attained', worst < 1e-12 and abs(np.sum((Q - lam*eta)**2) - np.sum((Q[1:, 1:] + Q[0, 0]*np.eye(3))**2)) < 1e-12)
Ls = []
for i in range(1, 4): L = np.zeros((4, 4)); L[0, i] = L[i, 0] = 1; Ls.append(L)
rat = []
for _ in range(2000):
    Q = rng.normal(size=(4, 4)); Q = (Q + Q.T)/2; lam = np.sum(Q*eta)/4; rat.append(sum(np.sum((L.T@Q + Q@L)**2) for L in Ls)/np.sum((Q - lam*eta)**2))
v3 = rng.normal(size=3); S3 = rng.normal(size=(3, 3)); S3 = S3 + S3.T; S3 -= np.trace(S3)/3*np.eye(3); Qv = np.zeros((4, 4)); Qv[0, 1:] = Qv[1:, 0] = v3; Qs = np.zeros((4, 4)); Qs[1:, 1:] = S3; Qt = np.diag([3., 1, 1, 1]); ex = [sum(np.sum((L.T@Q + Q@L)**2) for L in Ls)/np.sum((Q - np.sum(Q*eta)/4*eta)**2) for Q in (Qv, Qs, Qt)]
check('boost response on the three parts of a symmetric tensor: 6, 2 and 8', np.allclose(ex, [6, 2, 8]), '%.6f %.6f %.6f' % tuple(ex))
F = rng.normal(size=(4, 4)); F = F - F.T; check('boost response of the residual between 2 and 8, of a field strength exactly 2', min(rat) >= 2 - 1e-9 and max(rat) <= 8 + 1e-9 and abs(sum(np.sum((L.T@F + F@L)**2) for L in Ls)/np.sum(F**2) - 2) < 1e-12, '%.3f %.3f' % (min(rat), max(rat)))

# ---------- calibration: Weyl-squared term, transverse traceless waves ----------
t, x, y, z, ep = sp.symbols('t x y z epsilon'); f = sp.Function('f')(t, z); X = [t, x, y, z]; g = sp.diag(-1, 1, 1, 1); g[1, 2] = g[2, 1] = ep*f
h1 = sp.zeros(4, 4); h1[1, 2] = h1[2, 1] = f; r4 = range(4); et = sp.diag(-1, 1, 1, 1); D_ = lambda u, a: sp.diff(u, X[a])
Riem = {(a, b, c, d_): sp.expand((D_(D_(h1[a, d_], b), c) + D_(D_(h1[b, c], a), d_) - D_(D_(h1[a, c], b), d_) - D_(D_(h1[b, d_], a), c))/2) for a in r4 for b in r4 for c in r4 for d_ in r4}
Ric = sp.Matrix(4, 4, lambda b, d_: sp.expand(sum(et[a, a]*Riem[a, b, a, d_] for a in r4))); Rs = sp.expand(sum(et[a, a]*Ric[a, a] for a in r4))
W2 = sp.expand(sum(et[a, a]*et[b, b]*et[c, c]*et[d_, d_]*Riem[a, b, c, d_]**2 for a in r4 for b in r4 for c in r4 for d_ in r4) - 2*sum(et[a, a]*et[b, b]*Ric[a, b]**2 for a in r4 for b in r4) + Rs**2/3)
def EL(L): return sp.expand(sp.diff(L, f) - sum(sp.diff(sp.diff(L, D_(f, a)), X[a]) for a in (0, 3)) + sum(sp.diff(sp.diff(L, D_(D_(f, a), b)), X[a], X[b]) for a, b in ((0, 0), (3, 3), (0, 3))))
box = lambda u: -sp.diff(u, t, 2) + sp.diff(u, z, 2)
check('quadratic Weyl action of a wave is |box h|^2 (variation 2 box^2 f)', sp.simplify(EL(W2) - 2*box(box(f))) == 0)
M, be, k, w = sp.symbols('M beta k omega', positive=True)     # action (M^2/8) h box h - (beta/2)(box h)^2 per polarization pair, h_ij h_ij = 2 f^2
disp = lambda p2: (M**2/4)*p2 - be*p2**2                      # box -> p2
check('extra spin-two mode at m^2 = M^2/(4 beta)', sp.simplify(disp(M**2/(4*be))) == 0)
om, m2 = sp.symbols('Omega m2', positive=True); sol = sp.cos(om*t) - sp.cos(sp.sqrt(om**2 + m2)*t)
check('two histories with the same amplitude and rate but different futures', sol.subs(t, 0) == 0 and sp.diff(sol, t).subs(t, 0) == 0 and sp.simplify(sp.diff(sol, t, 2).subs(t, 0)) == m2)
p2 = sp.symbols('p2'); check('residues of the two spin-two poles have opposite sign', sp.simplify(sp.residue(1/disp(p2), p2, 0) + sp.residue(1/disp(p2), p2, M**2/(4*be))) == 0)
T4 = rng.normal(size=(4, 4)); T4 = (T4 + T4.T)/2; kp, La = .37, .21; tr = np.sum(eta*T4); Rc = kp*(T4 - tr*eta/2) + La*eta; R_ = np.sum(eta*Rc); sq = lambda A: np.sum((eta@A@eta)*A)
check('on shell the Weyl-squared term is a contact term plus shifts of G and Lambda', abs(sq(Rc) - R_**2/3 - (kp**2*(sq(T4) - tr**2/3) + 2/3*kp*La*tr - 4/3*La**2)) < 1e-12)

# ---------- calibration: Weyl geometry reduces to Einstein-Proca ----------
xx = sp.symbols('x0:4'); ph = 1 + xx[1]**2/5 + xx[0]*xx[2]/7; om_ = [xx[1]*xx[2]/3, xx[0]/4 + xx[3]**2/5, xx[2]*xx[0]/6, xx[1]/5]; gg = sp.diag(-(1 + xx[1]/6), 1 + xx[0]**2/7, 1 + xx[3]/5, 1 + xx[1]*xx[2]/9)
def scal(g):
    gi = g.inv(); G = [[[sum(gi[a, e]*(sp.diff(g[e, b], xx[c]) + sp.diff(g[e, c], xx[b]) - sp.diff(g[b, c], xx[e])) for e in r4)/2 for c in r4] for b in r4] for a in r4]
    R = lambda b, d: sum(sp.diff(G[a][b][d], xx[a]) - sp.diff(G[a][b][a], xx[d]) + sum(G[a][a][e]*G[e][b][d] - G[a][d][e]*G[e][b][a] for e in r4) for a in r4)
    return sum(gi[b, b]*R(b, b) for b in r4)
def RW(g, w): gi = g.inv(); s = sp.sqrt(-g.det()); return scal(g) - 6*sum(sp.diff(s*gi[a, a]*w[a], xx[a]) for a in r4)/s - 6*sum(gi[a, a]*w[a]**2 for a in r4)
Mv = 1; hh = gg*(ph/Mv)**2; Bw = [om_[a] - sp.diff(sp.log(ph), xx[a]) for a in r4]; pt = {xx[0]: .31, xx[1]: .22, xx[2]: -.17, xx[3]: .4}
l_ = float(RW(gg, om_).subs(pt)); r_ = float(((ph/Mv)**2*RW(hh, Bw)).subs(pt)); check('Weyl curvature scalar rescales covariantly onto the calibrated record', abs(l_ - r_) < 1e-9, '%.9f %.9f' % (l_, r_))
al = sp.symbols('alpha', positive=True); Rr, B2 = sp.symbols('R B2'); chi = M**2/(4*al); red = 2*al*chi*(Rr - 6*B2) - al*chi**2
check('calibrated action: M^2/2 (R - 2 Lambda) - 3 M^2 B^2 with Lambda = M^2/(16 alpha)', sp.simplify(red - (M**2/2*(Rr - 2*M**2/(16*al)) - 3*M**2*B2)) == 0)

# ---------- independent sectors ----------
eps = np.zeros((3, 3, 3))
for i, j, k_ in itertools.permutations(range(3)): eps[i, j, k_] = np.linalg.det(np.eye(3)[[i, j, k_]])
basis = []                                                    # derivative of K at a point: 18 numbers
for k_ in range(3):
    for i in range(3):
        for j in range(i, 3): a = np.zeros((3, 3, 3)); a[k_, i, j] = a[k_, j, i] = 1; basis.append(a)
mom = np.array([[sum(a[j, j, i] for j in range(3)) - sum(a[i, j, j] for j in range(3)) for a in basis] for i in range(3)])
mag = lambda a: (lambda m: (m + m.T)/2)(np.einsum('ikl,klj->ij', eps, a)); Nl = null_space(mom); im = np.array([mag(sum(c*a for c, a in zip(v, basis))).ravel() for v in Nl.T])
check('frame-dragging field: all five components free under the momentum constraint', np.linalg.matrix_rank(im) == 5 and abs(np.trace(im.reshape(-1, 3, 3), axis1=1, axis2=2)).max() < 1e-12)
X3 = sp.symbols('a1:4'); q3 = sp.Matrix(3, 3, lambda i, j: sp.Function('q%d%d' % (min(i, j), max(i, j)))(*X3))
lin = sum(sp.diff(sp.Function('q%d%d' % (min(i, j), max(i, j)))(*X3), X3[i], X3[j]) for i in range(3) for j in range(3)) - sum(sp.diff(sp.Function('q%d%d' % (i, i))(*X3), X3[j], 2) for i in range(3) for j in range(3))
check('energy constraint is solvable outward from a plane', sp.expand(lin).coeff(sp.diff(sp.Function('q11')(*X3), X3[0], 2)) == -1)

# tidal and frame-drag fields of a generic metric (lapse 1+..., no shift) against the Weyl tensor at one event, by exact differentiation
tt = sp.symbols('t'); Xs = (tt,) + X3; rr = lambda: sp.Rational(int(rng.integers(-9, 10)), 20)
def poly(): return sum(rr()*a for a in Xs) + sum(rr()*a*b for a in Xs for b in Xs)
qs = sp.zeros(3, 3)
for i in range(3):
    for j in range(i, 3): qs[i, j] = qs[j, i] = sp.Rational(int(i == j)) + poly()
Nl_ = 1 + poly(); g4 = sp.zeros(4, 4); g4[0, 0] = -Nl_**2; g4[1:, 1:] = qs; zero = {v: 0 for v in Xs}
ev = lambda M: np.array(sp.Matrix(M).subs(zero), dtype=float)
def curvature(g, xs):                                          # value at the origin of the Riemann tensor, all indices down
    m = len(xs); g0 = ev(g); gi = np.linalg.inv(g0); d1 = np.array([ev(sp.diff(g, a)) for a in xs]); d2 = np.array([[ev(sp.diff(g, a, b)) for b in xs] for a in xs])
    G = .5*(np.einsum('bac->abc', d1) + np.einsum('cab->abc', d1) - d1)      # G[a,b,c] = Gamma_{a bc}
    R = .5*(np.einsum('bcad->abcd', d2) + np.einsum('adbc->abcd', d2) - np.einsum('bdac->abcd', d2) - np.einsum('acbd->abcd', d2))
    R = R + np.einsum('ef,ebc,fad->abcd', gi, G, G) - np.einsum('ef,ebd,fac->abcd', gi, G, G); return g0, gi, G, R
g0, gi, G4, R4 = curvature(g4, Xs); q0, qi0, G3, R3 = curvature(qs, X3); Rc4 = np.einsum('ac,abcd->bd', gi, R4); Rs4 = np.einsum('bd,bd', gi, Rc4)
W4 = R4 - .5*(np.einsum('ac,bd->abcd', g0, Rc4) - np.einsum('ad,bc->abcd', g0, Rc4) - np.einsum('bc,ad->abcd', g0, Rc4) + np.einsum('bd,ac->abcd', g0, Rc4)) + Rs4/6*(np.einsum('ac,bd->abcd', g0, g0) - np.einsum('ad,bc->abcd', g0, g0))
El = W4[1:, 0, 1:, 0]; Ks = sp.diff(qs, tt)/(2*Nl_); K0_ = ev(Ks); dK = np.array([ev(sp.diff(Ks, a)) for a in X3]); GU = np.einsum('ae,ebc->abc', qi0, G3)
nK = dK - np.einsum('eki,ej->kij', GU, K0_) - np.einsum('ekj,ie->kij', GU, K0_); th = np.trace(K0_); tf = lambda M: M - np.trace(M)/3*np.eye(3)
check('tidal field from the record equals the electric Weyl tensor', np.abs(El - tf(np.einsum('kl,kilj->ij', qi0, R3) + th*K0_ - K0_@K0_ - .5*Rc4[1:, 1:])).max() < 1e-12)
Mg = .5*np.einsum('ikl,klj->ij', eps, W4[1:, 1:, 1:, 0]); Hd = np.einsum('kli,klj->ij', eps, nK); Hd = (Hd + Hd.T)/2; sg = np.sign(np.sum(Mg*Hd))
check('frame-drag field from the record equals the magnetic Weyl tensor up to orientation', np.abs(Mg - sg*Hd).max() < 1e-12 and np.abs(Hd).max() > .05, 'sign %+d' % sg)
check('momentum constraint is the mixed Ricci component', np.abs(np.einsum('jji->i', nK) - np.einsum('ijj->i', nK) - Rc4[0, 1:]).max() < 1e-12)

# ---------- recovery on energy-bounded states ----------
dH, dK = 12, 30; E_ = np.arange(dH)*1.; V = np.linalg.qr(rng.normal(size=(dK, dH)))[0] + .01*rng.normal(size=(dK, dH)); C = np.linalg.norm(V, 2); A = herm(dH); A = A/np.linalg.norm(A, 2)
Vi = np.linalg.qr(V)[0]; bA = Vi@A@Vi.conj().T + np.trace(A).real/dH*(np.eye(dK) - Vi@Vi.conj().T); EN = V.conj().T@bA@V - A; good = True
for _ in range(300):
    v = rng.normal(size=dH)*np.exp(-E_*rng.uniform(.2, 1.5)); v = v/np.linalg.norm(v); en = np.sum(v**2*E_)
    for Lc in (2, 4, 8): P = np.diag((E_ < Lc).astype(float)); good &= abs(v@EN@v) <= np.linalg.norm(P@EN@P, 2) + 2*(C**2 + 1)*np.sqrt(en/Lc) + 1e-12
check('uniform recovery bound on energy-bounded states', good)
print('structure.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
