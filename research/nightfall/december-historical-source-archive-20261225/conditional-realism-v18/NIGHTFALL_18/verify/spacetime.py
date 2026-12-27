#!/usr/bin/env python3
"""Section 7: spacetime from observers.

Three-dimensional records only: metric q, momentum p, scalar, vector on a 3-torus, evolved with a law of the class L and
a clock energy H(e, y, sqrt q), y = q^ij j_i j_j. No spacetime is used in the evolution. The four-dimensional metric at the
event (observer x, reading t) is then computed from the record at any instant through that event:
    g_tt = 2 H H_y,   g_ti = 2 H_y j_i - g_tt d_i tau,   g_ij = q_ij - d_i tau N_j - d_j tau N_i + g_tt d_i tau d_j tau,   N_i = 2 H_y j_i.
"""
import json, os, sys, numpy as np, sympy as sp
import orders as o
from orders import E, geometry, energy_density, momentum_density, flow, relabel, smooth, size, law, grad, n
ok = bad = 0
def check(name, c, note=''):
    global ok, bad
    ok += bool(c); bad += not c; print(('PASS ' if c else 'FAIL ') + name + (' [' + note + ']' if note else ''), flush=True)

# ---------- 1. Theorem 7.1, Theorem 7.2, Corollary 7.3: algebra, for every homogeneous clock energy and every equation of state ----------
e, y, s, c2 = sp.symbols('e y s c2'); f = sp.Function('f'); H = s*f(e/s, y/s**2); He, Hy, Hs = (sp.diff(H, v) for v in (e, y, s))
Q = c2*He**2 + 2*Hy*(H - 2*y*Hy); T = lambda g: (c2*He + e*Hy)*sp.diff(g, e) + (H - 2*y*Hy)*sp.diff(g, y) + s*Hy*sp.diff(g, s); zero = lambda x: sp.simplify(sp.expand(x.doit())) == 0
check('tilt of the clock energy is Q, tilt of H_y is half the y-derivative of Q', zero(T(H) - Q) and zero(T(Hy) - sp.diff(Q, y)/2))
check('norm of the normal part of an advance is -c^2 H_e^2 exactly when Q = 0', zero(2*H*Hy - 4*y*Hy**2 + c2*He**2 - Q))
m, v, c = sp.symbols('m v c', positive=True); rho = sp.Function('rho')(m); P = m*sp.diff(rho, m) - rho; g2 = 1/(1 - v**2/c**2)
Ee, r = -((rho + P)*g2 - P), (rho + P)*g2*v/c**2; Y, ff = r**2, -m*sp.sqrt(g2)
D = sp.Matrix([[sp.diff(Ee, m), sp.diff(Ee, v)], [sp.diff(Y, m), sp.diff(Y, v)]]).T.inv()*sp.Matrix([sp.diff(ff, m), sp.diff(ff, v)]); fE, fY = sp.simplify(D[0]), sp.simplify(D[1])
check('a perfect fluid with any equation of state solves Q = 0', sp.simplify(c**2*fE**2 + 2*fY*(ff - 2*Y*fY)) == 0)
one = lambda x: sp.simplify(x.subs(c, 1)) == 0; fs = ff - Ee*fE - 2*Y*fY
check('pressure -H_s/H_e, velocity 2 H_y j/H_e and (rho+P) gamma^2 = H_e/(2 s H_y)', one(-fs/fE - P) and one(2*fY*r/fE - v) and one(fE/(2*fY) - (rho + P)*g2))
gg = sp.symbols('g', positive=True); W_ = m*sp.diff(rho, m); cs = m*sp.diff(rho, m, 2)/sp.diff(rho, m); Eg, Yg = W_*gg - P, W_**2*gg*(gg - 1)          # g = gamma^2, e = -s Eg, y = s^2 Yg, c = 1
Jg = sp.diff(-Eg, m)*sp.diff(Yg, gg) - sp.diff(-Eg, gg)*sp.diff(Yg, m); check('(7.12): the change from (density, gamma^2) to (e, y) degenerates only at the speed 1/c_s', sp.simplify(Jg + W_**2*sp.diff(rho, m)*gg*(1 - cs*(1 - 1/gg))) == 0)
Dg = sp.Matrix([[sp.diff(-Eg, m), sp.diff(-Eg, gg)], [sp.diff(Yg, m), sp.diff(Yg, gg)]]).T.inv()*sp.Matrix([sp.diff(-m*sp.sqrt(gg), m), sp.diff(-m*sp.sqrt(gg), gg)])
check('H_e = gamma/rho\' and H_y = 1/(2 s nu gamma rho\'^2), so density and gamma are functions of H_e and H_y', sp.simplify(Dg[0] - sp.sqrt(gg)/sp.diff(rho, m)) == 0 and sp.simplify(Dg[1] - 1/(2*m*sp.sqrt(gg)*sp.diff(rho, m)**2)) == 0)
F0, Fa, Fb, Faa, Fab = sp.symbols('F0 Fa Fb Faa Fab'); a_s, b_s = e/s, y/s**2; hv, he, hy, hee, hey, hes = s*F0, Fa, Fb/s, Faa/s, Fab/s**2, -(a_s*Faa + 2*b_s*Fab)/s          # H = s F(e/s, y/s^2) and its derivatives
check('change of the lapse under a tilt: X H_e = -2 H_e H_y j, for every clock energy with Q = 0', sp.expand((c2*he + e*hy)*hee + (hv - 2*y*hy)*hey + s*hy*hes + he*hy - (c2*he*hee + hey*(hv - 2*y*hy) + hy*(he - 2*y*hey))) == 0)
z = sp.symbols('z'); h = sp.Function('h'); H1 = e*h(c2*y/e**2); Q1 = (c2*sp.diff(H1, e)**2 + 2*sp.diff(H1, y)*(H1 - 2*y*sp.diff(H1, y))).subs(y, z*e**2/c2).doit(); hp = sp.diff(h(z), z)
check('without dependence on the spacing of the clocks, Q = c^2 (h - 2z h\')(h + 2(1-z) h\'), so H^2 = const (e^2 - c^2 y)', sp.simplify(Q1 - c2*(h(z) - 2*z*hp)*(h(z) + 2*(1 - z)*hp)) == 0)

# several fields: two scalars and two vectors, all couplings matrices that depend on the scalars; the tilt of e contains only the matrix products s1 s2, b1 b2, b4 b3
Xx = sp.symbols('x1:4'); nx = sp.Function('n')(*Xx); fx = lambda w: sp.Function(w)(*Xx); u01 = sp.symbols('u0 u1'); T2, R3 = (0, 1), range(3); dd = sp.diff; t1 = sp.Symbol('t1')
F2, P2 = [fx('f%d' % a) for a in T2], [fx('p%d' % a) for a in T2]; B2, E2_ = [[fx('B%d%d' % (a, i)) for i in R3] for a in T2], [[fx('E%d%d' % (a, i)) for i in R3] for a in T2]; cur = lambda a, i, j: dd(B2[a][j], Xx[i]) - dd(B2[a][i], Xx[j]); dv2 = [sum(dd(E2_[a][i], Xx[i]) for i in R3) for a in T2]
Mt = {k: (lambda a, b, c_: sp.Matrix([[a, b], [b, c_]]))(*[sp.Function(k + w)(*u01) for w in 'abc']) for k in ('s1', 's2', 'b1', 'b2', 'b3', 'b4')}; on2 = lambda x: x.subs(dict(zip(u01, F2))); Cc = {k: q_.applyfunc(on2) for k, q_ in Mt.items()}; bil = lambda q_, a, b: sum(q_[i, j]*a[i]*b[j] for i in T2 for j in T2)
def dens2(q_): return bil(q_['s1'], P2, P2)/2 + sum(bil(q_['s2'], [dd(F2[a], x) for a in T2], [dd(F2[a], x) for a in T2])/2 + bil(q_['b1'], [E2_[a][i] for a in T2], [E2_[a][i] for a in T2])/2 + bil(q_['b3'], [B2[a][i] for a in T2], [B2[a][i] for a in T2])/2 for i, x in enumerate(Xx)) + bil(q_['b4'], dv2, dv2)/2 + sum(bil(q_['b2'], [cur(a, i, j) for a in T2], [cur(a, i, j) for a in T2]) for i in R3 for j in R3)/4
mv = lambda k, a, vec_: sum(Cc[k][a, b]*vec_[b] for b in T2); dl2 = [(F2[a], nx*mv('s1', a, P2)) for a in T2] + [(P2[a], sum(dd(nx*mv('s2', a, [dd(f_, x) for f_ in F2]), x) for x in Xx) - nx*on2(dd(dens2(Mt), u01[a]))) for a in T2]
dl2 += [(B2[a][i], nx*mv('b1', a, [E2_[b][i] for b in T2]) - dd(nx*mv('b4', a, dv2), Xx[i])) for a in T2 for i in R3] + [(E2_[a][i], sum(dd(nx*mv('b2', a, [cur(b, j, i) for b in T2]), Xx[j]) for j in R3) - nx*mv('b3', a, [B2[b][i] for b in T2])) for a in T2 for i in R3]
de2 = sp.expand(dd(dens2(Cc).subs({q_: q_ + t1*w for q_, w in dl2}, simultaneous=True).doit(), t1).subs(t1, 0).doit()); S12, B12, B43 = Cc['s1']*Cc['s2'], Cc['b1']*Cc['b2'], Cc['b4']*Cc['b3']
check('several fields with couplings that depend on the scalars: the bracket contains the matrix products s1 s2, b1 b2 and b3 b4', all(sp.simplify(sp.expand(de2.coeff(dd(nx, Xx[k])) - 2*(bil(S12, P2, [dd(f_, Xx[k]) for f_ in F2]) + sum(bil(B12, [E2_[a][i] for a in T2], [cur(a, k, i) for a in T2]) for i in R3) - bil(B43, dv2, [B2[a][k] for a in T2])))) == 0 for k in R3)
      and all(sp.expand(de2.coeff(dd(nx, Xx[i], Xx[j]))) == 0 for i in R3 for j in R3))
An, gn = sp.symbols('A g', positive=True); Lx = ((An**2 - gn**2)/2)**2; pn = sp.diff(Lx, An); en_ = pn*An - Lx; en_p = sp.diff(en_, An)/sp.diff(pn, An); en_g = sp.diff(en_, gn) - en_p*sp.diff(pn, gn)          # Lagrangian X^2: normal derivative A, gradient g
check('outside the class: a scalar with the Lagrangian X^2 closes with speed 1, although its waves travel at 1/sqrt(3)', sp.simplify(en_p*(-sp.diff(Lx, gn)) + en_g*An - 2*pn*gn) == 0 and sp.simplify((-sp.diff(Lx, gn, 2)/sp.diff(Lx, An, 2)).subs(gn, 0) - sp.Rational(1, 3)) == 0)
k18 = sp.symbols('k0:18'); it_ = iter(k18); dP = [[[None]*3 for _ in R3] for _ in R3]
for l_ in R3:
    for i in R3:
        for j in range(i, 3): dP[l_][i][j] = dP[l_][j][i] = next(it_)
check('Lemma 6.3: divergence and gradient of the trace are independent functions of the first derivatives of p', sp.Matrix([sum(dP[l_][l_][i] for l_ in R3) for i in R3] + [sum(dP[i][j][j] for j in R3) for i in R3]).jacobian(k18).rank() == 6)

# ---------- 2. an exact universe of dust, seen from tilted instants; only three-dimensional formulas are applied to it ----------
t_, r_, a_, b_ = sp.symbols('t r a b', real=True); mu = r_**3*(1 + sp.sin(r_)/5); tb = -1 - sp.cos(r_)/10; Rr = (sp.Rational(9, 2)*mu)**sp.Rational(1, 3)*(t_ - tb)**sp.Rational(2, 3)
g4 = sp.diag(-1, sp.diff(Rr, r_)**2, Rr**2, Rr**2*sp.sin(a_)**2); X4 = (t_, r_, a_, b_); X3 = X4[1:]; tau = sp.sin(r_)*sp.Rational(3, 20)*(1 + sp.cos(a_)/2 + sp.sin(b_)/3)
dt = [sp.diff(tau, x) for x in X3]; g4i = g4.inv(); nl = sp.Matrix([1] + [-x for x in dt])                     # normal covector of t = tau (up to norm)
nn = sp.sqrt(-(nl.T*g4i*nl)[0]); ul = -nl/nn; up = g4i*ul                                                         # u_a, u^a future pointing
q4 = sp.Matrix(3, 3, lambda i, j: g4[i+1, j+1] - dt[i]*dt[j])
def lie(a1, b1): return sum(up[k]*sp.diff(g4[a1, b1], X4[k]) for k in range(4)) + sum(g4[k, b1]*sp.diff(up[k], X4[a1]) + g4[a1, k]*sp.diff(up[k], X4[b1]) for k in range(4))
Kij = [[(lie(i+1, j+1) + dt[i]*lie(0, j+1) + dt[j]*lie(i+1, 0) + dt[i]*dt[j]*lie(0, 0))/2 for j in range(3)] for i in range(3)]
import mpmath as mp
mp.mp.dps = 40; Kf = sp.lambdify((t_, r_, a_, b_), Kij, 'mpmath'); qf = sp.lambdify((t_, r_, a_, b_), q4.tolist(), 'mpmath'); tf = sp.lambdify((r_, a_, b_), tau, 'mpmath'); dtf = sp.lambdify((r_, a_, b_), dt, 'mpmath'); hh = mp.mpf(10)**-9
qx = lambda x: mp.matrix(qf(tf(*x), *x)); Kx = lambda x: mp.matrix(Kf(tf(*x), *x)); I3 = range(3)
def sh(x, *st):
    x = list(x)
    for i, k in st: x[i] += k*hh
    return x
def D1(F, x, i): return (F(sh(x, (i, 1))) - F(sh(x, (i, -1))))/(2*hh)
def chris(x):
    qi = qx(x)**-1; dq = [D1(qx, x, i) for i in I3]; G = [mp.matrix(3, 3) for _ in I3]
    for i in I3:
        for j in I3:
            for k in I3: G[i][j, k] = sum(qi[i, l]*(dq[j][l, k] + dq[k][l, j] - dq[l][j, k]) for l in I3)/2
    return G
def record(x):
    """energy density e and momentum density j from q and p alone, a1 = 2 kappa, a2 = -kappa, a4 = -1/(2 kappa), kappa = 1"""
    q = qx(x); qi = q**-1; G = chris(x); dG = []
    for l in I3: A, B = chris(sh(x, (l, 1))), chris(sh(x, (l, -1))); dG.append([(A[i] - B[i])/(2*hh) for i in I3])
    Rc = lambda j, k: sum(dG[i][i][j, k] - dG[k][i][j, i] + sum(G[i][i, l]*G[l][j, k] - G[i][k, l]*G[l][j, i] for l in I3) for i in I3)
    R = sum(qi[j, k]*Rc(j, k) for j in I3 for k in I3); s_ = mp.sqrt(mp.det(q))
    pm = lambda x: (lambda q, K: mp.sqrt(mp.det(q))/2*(q**-1*K - mp.eye(3)*sum((q**-1*K)[i, i] for i in I3)))(qx(x), Kx(x))     # p^i_j
    p = pm(x); en = (2*sum((p*p)[i, i] for i in I3) - sum(p[i, i] for i in I3)**2)/s_ - s_*R/2; dp = [D1(pm, x, i) for i in I3]
    j_ = [-2*(sum(dp[k][k, i] for k in I3) - sum(G[l][k, i]*p[k, l] for k in I3 for l in I3)) for i in I3]; return q, qi, s_, en, j_
dev = 0; big = 0
for x in ([mp.mpf('.9'), mp.mpf('1.1'), mp.mpf('.4')], [mp.mpf('1.4'), mp.mpf('.7'), mp.mpf('2.3')], [mp.mpf('2.1'), mp.mpf('1.9'), mp.mpf('-1.2')]):
    q, qi, s_, en, j_ = record(x); y_ = sum(qi[a, b]*j_[a]*j_[b] for a in I3 for b in I3); w = mp.sqrt(en**2 - y_); td = dtf(*x)
    dev = max([dev] + [abs(j_[i]/w + td[i]) for i in I3]); big = max([big] + [abs(k) for k in td])                               # N_i = g(d_t, E_i) = -d_i tau
check('exact inhomogeneous dust universe: the record of a tilted instant returns the four-dimensional metric', en < 0 and dev < 1e-6, 'largest tilt %.2f, deviation %.0e' % (big, dev))

# ---------- 3. Theorem 7.1: clocks in closed form, with their derivatives ----------
k2 = sp.symbols('k2'); Yk = k2*y; A = (-2*e + sp.sqrt(4*e**2 - 3*Yk))/3; rad = sp.Rational(3, 4)*(A - Yk/A)
Ys, Es = y/s**2, e/s; gs = (Es**2 + 2*Ys + sp.sqrt(Es**4 + 8*Es**2*Ys))/(2*(Es**2 - Ys))                          # rho = nu^(1/2): pressure -rho/2, speed of sound imaginary
CL = {'dust': -sp.sqrt(e**2 - Yk), 'pressure -rho/2': -s*(2*Es/(gs + 1))**2*sp.sqrt(gs), 'stiff fluid (massless scalar)': -sp.sqrt(s*(sp.sqrt(e**2 - Yk) - e)), 'radiation': -s*(rad/s)**sp.Rational(3, 4)/sp.sqrt(1 - Yk/A**2),
      'Newtonian kinetic energy': (e - sp.sqrt(e**2 - 2*Yk))/2, 'energy that ignores motion': e + 0*y}
FN = {k: [sp.lambdify((e, y, s, k2), sp.diff(H, *a) if a else H, 'numpy') for a in ((), (e,), (y,), (s,))] for k, H in CL.items()}
for k in ('dust', 'stiff fluid (massless scalar)', 'radiation'):
    H = CL[k]; val = [abs(complex((k2*sp.diff(H, e)**2 + 2*sp.diff(H, y)*(H - 2*y*sp.diff(H, y))).subs({e: -sp.Rational(17 + 3*i, 10), y: sp.Rational(7 + 4*i, 20), s: sp.Rational(6, 5), k2: sp.Rational(13, 10)}).evalf(30))) for i in range(3)]
    check('Q = 0: ' + k, max(val) < 1e-20)
def parts(x, L): qi, sq = geometry(x[0])[:2]; en = energy_density(x, L); j = sum(momentum_density(x)); ju = E('ij...,j...->i...', qi, j); return qi, sq, en, j, ju, E('i...,i...->...', j, ju)
def hflow(N, x, L, kind, k_):
    """Hamiltonian vector field of the integral of N H"""
    qi, sq, en, j, ju, yy = parts(x, L); h0, h1, h2, h3 = (F(en, yy, sq, k_) for F in FN[kind])
    X = [a + b for a, b in zip(flow(N*h1, x, L), relabel(2*N*h2*ju, x))]; X[1] = X[1] + N*(h2*E('i...,j...->ij...', ju, ju) - .5*sq*h3*qi); return X
def run(x, N, L, kind, k_, steps=6):
    """advance the readings by N(x) in a straight process, Runge-Kutta of order four"""
    d = 1/steps; add = lambda a, b, w: [u + w*v for u, v in zip(a, b)]
    for _ in range(steps):
        a1 = hflow(N, x, L, kind, k_); a2 = hflow(N, add(x, a1, d/2), L, kind, k_); a3 = hflow(N, add(x, a2, d/2), L, kind, k_); a4 = hflow(N, add(x, a3, d), L, kind, k_)
        x = [u + d/6*(p + 2*q + 2*r + w) for u, p, q, r, w in zip(x, a1, a2, a3, a4)]
    return x
def g4d(x, tau, L, kind, k_):
    qi, sq, en, j, ju, yy = parts(x, L); h0, h1, h2, h3 = (F(en, yy, sq, k_) for F in FN[kind]); tt = 2*h0*h2*np.ones_like(en); N_ = 2*h2*j; d = grad(tau); g = np.zeros((4, 4) + en.shape)
    g[0, 0] = tt; g[0, 1:] = g[1:, 0] = N_ - tt*d; M = E('i...,j...->ij...', d, N_); g[1:, 1:] = x[0] - M - np.swapaxes(M, 0, 1) + tt*E('i...,j...->ij...', d, d); return g
closed = lambda k_: law(a=[1.4, -.7, .05, -k_/1.4, .4], s=[1.1, k_/1.1], e=[1.7, k_/1.7, .6, k_/.6])
o.rng = np.random.default_rng(11)
def start():
    x = o.random_state(); x[1] = .25*x[1] + 1.1*np.eye(3)[:, :, None, None, None]
    for i in (2, 3, 4, 5): x[i] = .3*x[i]
    return x
x0 = start(); g1 = np.arange(n)*2*np.pi/n; S1 = np.sin(g1)[:, None, None]*(1 + .5*np.cos(g1)[None, :, None] + .4*np.sin(g1)[None, None, :]); pl = [0, n//2]     # S1 = 0 on two planes
eps = .06; tA = eps*(1 + smooth(.4)); tB = tA + eps*S1; tC = tA - .7*eps*S1
def spread(kind, k_, L, x0=x0):
    """largest difference of the four-dimensional metric, and of the recorded lengths, at common events of three instants reached by different processes"""
    rA, rB = run(x0, tA, L, kind, k_), run(x0, tB, L, kind, k_); rC = run(run(x0, eps*.5*(1 + 0*S1), L, kind, k_), tC - .5*eps, L, kind, k_)
    G = [g4d(r, t, L, kind, k_)[:, :, pl] for r, t in ((rA, tA), (rB, tB), (rC, tC))]; ql = [r[0][:, :, pl] for r in (rA, rB, rC)]
    assert all(np.isfinite(t).all() for t in G), 'left the domain'
    return max(size(G[0] - G[1]), size(G[0] - G[2])), max(size(ql[0] - ql[1]), size(ql[0] - ql[2])), G[0]
if '--fine' in sys.argv:                                  # GRID=24 python3 spacetime.py --fine : the mismatch falls as the fourth power of the step
    for st in (4, 8, 16): run.__defaults__ = (st,); q = spread('dust', 1., closed(1.)); print('grid %d, %2d steps: metric of events agrees to %.1e, recorded lengths differ by %.1e' % (n, st, *q[:2]), flush=True)
    sys.exit()
res = {}; rows = []                                       # rows: the numbers of Figure 1
for kind in ('dust', 'stiff fluid (massless scalar)', 'radiation'):
    for k_ in (1., 1.3):
        a, b, G = spread(kind, k_, closed(k_)); res[kind, k_] = a; rows.append([kind, k_, True, a, b]); ev = np.linalg.eigvalsh(np.moveaxis(G, (0, 1), (-2, -1)))
        check('one metric of events, clocks: %s, c^2 = %.1f' % (kind, k_), a < 3e-6 and b > 1e3*a and (ev[..., 0] < 0).all() and (ev[..., 1] > 0).all(), 'metric agrees to %.0e, recorded lengths differ by %.0e, signature -+++' % (a, b))
alt = lambda **w: law(**{**dict(a=[1.4, -.7, .05, -1/1.4, .4], s=[1.1, 1/1.1], e=[1.7, 1/1.7, .6, 1/.6]), **w}); ref = res['dust', 1.]
for name, kind, k_, L in (('clocks with Newtonian kinetic energy', 'Newtonian kinetic energy', 1., alt()), ('clocks whose energy ignores motion', 'energy that ignores motion', 1., alt()),
                          ('clocks with another limiting speed than the fields', 'dust', 1.3, alt()), ('a scalar with its own speed', 'dust', 1., alt(s=[1.1, 3/1.1])), ('a vector with its own speed', 'dust', 1., alt(e=[1.7, 2/1.7, .6, 1/.6])),
                          ('gravity with its own speed', 'dust', 1., alt(a=[1.4, -.7, .05, -1.2/1.4, .4])), ('another kinetic coefficient', 'dust', 1., alt(a=[1.4, -.66, .05, -1/1.4, .4]))):
    a, b, G = spread(kind, k_, L); rows.append([name, k_, False, a, b]); check('no metric of events: ' + name, a > 50*ref, 'mismatch %.0e against %.0e' % (a, ref))

# a massless vector: light. Gauss's law div E = 0 replaces the condition on longitudinal waves
Lm = law(a=[1.4, -.7, .05, -1/1.4, .4], s=[1.1, 1/1.1], e=[1.7, 1/1.7, 0., 0.]); F_ = lambda t: np.fft.fftn(t, axes=(-3, -2, -1)); kk = sum(k*k for k in o.KS); kk = np.where(kk == 0, 1, kk); dv = sum(1j*o.KS[i]*F_(x0[5][i]) for i in range(3))
xm = [t.copy() for t in x0]; xm[5] = xm[5] + np.stack([np.fft.ifftn(1j*o.KS[i]*dv/kk).real for i in range(3)]); div_ = size(sum(o.d(xm[5][i], i) for i in range(3)))
a, b, G = spread('dust', 1., Lm, xm); rows.append(['light', 1., True, a, b]); check("one metric of events with a massless vector and Gauss's law", a < 3e-6 and b > 1e3*a and div_ < 1e-12, 'metric agrees to %.0e' % a)
a, b, G = spread('dust', 1., Lm); rows.append(["a massless vector without Gauss's law", 1., False, a, b]); check("no metric of events: a massless vector without Gauss's law", a > 50*ref, 'mismatch %.0e against %.0e' % (a, ref))
if '--data' in sys.argv: json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'spacetime_data.json'), 'w'), indent=1); sys.exit()

# ---------- 4. Theorem 7.2: the reconstructed metric obeys Einstein's equation, with the clocks as a perfect fluid ----------
def einstein(kind, h=.012):
    """all ten components of G + Lambda g - kappa (T_scalar + T_clocks) for the metric of events; time derivatives by five-point differences"""
    kap, Lam = .7, .28; L = law(a=[2*kap, -kap, 0., -1/(2*kap), Lam/kap], s=[1.1, 1/1.1], e=[1.7, 1/1.7, 0., 0.]); x = [t.copy() for t in x0]; x[4] = 0*x[4]; x[5] = 0*x[5]; x[2] = 2.5*x[2]; x[3] = 2.5*x[3]
    one = np.ones((n,)*3); seq = {0: x}
    for sg in (1, -1):
        w = x
        for i in range(1, 5): w = run(w, sg*h*one, L, kind, 1., 2); seq[sg*i] = w
    g = {i: g4d(seq[i], 0*one, L, kind, 1.) for i in seq}; ph = {i: seq[i][2] for i in seq}; dt = lambda F, i: (8*(F[i+1] - F[i-1]) - (F[i+2] - F[i-2]))/(12*h)
    def chr4(i):
        gi = np.moveaxis(np.linalg.inv(np.moveaxis(g[i], (0, 1), (-2, -1))), (-2, -1), (0, 1)); D = np.concatenate([dt(g, i)[None], grad(g[i])])      # D[c, a, b]
        return gi, .5*E('ad...,bdc...->abc...', gi, D + E('cdb...->bdc...', D) - E('dbc...->bdc...', D))
    Ga = {i: chr4(i)[1] for i in range(-2, 3)}; gi, G0 = chr4(0); dG = np.concatenate([dt(Ga, 0)[None], grad(G0)])
    Ric = E('aabc...->bc...', dG) - E('caba...->bc...', dG) + E('aad...,dbc...->bc...', G0, G0) - E('acd...,dba...->bc...', G0, G0); R = E('ab...,ab...->...', gi, Ric)
    dp = np.concatenate([dt(ph, 0)[None], grad(ph[0])]); V = L['u']*(ph[0]**2/2 + ph[0]**4/4); Ts = (E('a...,b...->ab...', dp, dp) - .5*g[0]*E('ab...,a...,b...->...', gi, dp, dp))/1.1 - g[0]*V
    qi, sq, en, j, ju, yy = parts(x, L); h0, h1, h2, h3 = (F(en, yy, sq, 1.) for F in FN[kind]); P_ = -h3/h1; g2_ = 1/(1 - 4*yy*h2**2/h1**2); rP = h1/(2*sq*h2)/g2_; ul_ = g[0][0]/np.sqrt(-g[0][0, 0])
    Tc = rP*E('a...,b...->ab...', ul_, ul_) + P_*g[0]; res_ = Ric - .5*R*g[0] + Lam*g[0] - kap*(Ts + Tc); return size(res_), size(kap*Tc), size(kap*Ts), size(Ric), P_.max()
for kind in ('dust', 'radiation', 'stiff fluid (massless scalar)'):
    a, b1, b2, b3, P_ = einstein(kind); check("Einstein's equation for the reconstructed metric, clocks: " + kind, a < 2e-3*b3 and min(b1, b2) > 100*a, 'residual %.0e, curvature %.1f, clocks %.1f, scalar %.2f, largest pressure %.2f' % (a, b3, b1, b2, P_))

# ---------- 5. Theorem 7.1(b): the recorded lengths alone detect every violation; signature from the sign of c^2 ----------
def comm(N, M, x, L, kind, k_, h=1e-5):
    a, b = hflow(N, x, L, kind, k_), hflow(M, x, L, kind, k_); D = lambda K, w: [(p - q)/(2*h) for p, q in zip(hflow(K, [u + h*v for u, v in zip(x, w)], L, kind, k_), hflow(K, [u - h*v for u, v in zip(x, w)], L, kind, k_))]
    return [p - q for p, q in zip(D(M, a), D(N, b))]
N, M = 1 + smooth(.3), 1 + smooth(.4); good = size(comm(N, M, x0, closed(1.), 'dust', 1.)[0]); worst = []
base = dict(a=[1.4, -.7, .05, -1/1.4, .4], s=[1.1, 1/1.1], e=[1.7, 1/1.7, .6, 1/.6])
for key, i in (('a', 1), ('a', 3), ('s', 1), ('e', 1), ('e', 3)):
    b = {k: list(w) for k, w in base.items()}; b[key][i] *= 1.15; worst.append(size(comm(N, M, x0, law(**b), 'dust', 1.)[0]))
for kind, k_ in (('Newtonian kinetic energy', 1.), ('dust', 1.15)): worst.append(size(comm(N, M, x0, closed(1.), kind, k_)[0]))
check('changing any single constant, or the energy of the clocks, shows in the recorded lengths alone', good < 1e-5 and min(worst) > 30*good, 'closed %.0e, altered at least %.0e' % (good, min(worst)))
Le = closed(-.8); cc = max(size(t) for t in comm(N, M, x0, Le, 'dust', -.8)); G = g4d(x0, 0*tA, Le, 'dust', -.8); ev = np.linalg.eigvalsh(np.moveaxis(G, (0, 1), (-2, -1)))
check('c^2 < 0 also closes, and the metric of events is then Riemannian', cc < 2e-4 and (ev > 0).all(), 'disagreement %.0e, signature ++++' % cc)
# ---------- 6. Proposition 7.5: waves on a homogeneous record for both signs of c^2 ----------
def waves(k_, ks=(1, 2, 3, 4, 5, 6), T=.5, amp=1e-7, st=12):
    """relative amplitude at time T of transverse traceless waves cos(k x3) that start at rest, all in one run, and the same from the wave equation"""
    L = law(a=[1.4, -.7, 0., -k_/1.4, .4], s=[1.1, k_/1.1], e=[1.7, k_/1.7, .6, k_/.6]); one = np.ones((n,)*3); I3 = np.eye(3)[:, :, None, None, None]*one; zv = np.zeros((3, n, n, n)); w = sum(np.cos(k*o.XG[2]) for k in ks)
    z0 = [1.*I3, -1.*I3, .3*one, .2*one, zv, zv]; z1 = [t.copy() for t in z0]; z1[0][0, 0] += amp*w; z1[0][1, 1] -= amp*w; z1[1][0, 0] += amp*w; z1[1][1, 1] -= amp*w       # p^i_j unchanged
    a2 = [1.]
    for i in range(2*st): z0 = run(z0, T/(2*st)*one, L, 'dust', k_, 1); a2.append(z0[0][0, 0, 0, 0, 0])
    z1 = run(z1, T*one, L, 'dust', k_, st); d = (z1[0][0, 0] - z0[0][0, 0])/z0[0][0, 0]; num = np.array([2*(d*np.cos(k*o.XG[2])).mean()/amp for k in ks])
    lna = np.log(np.array(a2))/2; dt = T/st; ts = np.linspace(0, T, 2*st + 1); poly = np.polyfit(ts, lna, 8); dp = np.polyder(poly); rhs = lambda t, u, v, k: (v, -3*np.polyval(dp, t)*v - k_*k*k*np.exp(-2*np.polyval(poly, t))*u); ex = []
    for k in ks:
        u, v, N_ = 1., 0., 2000; h = T/N_
        for i in range(N_):
            t = i*h; a1 = rhs(t, u, v, k); b1 = rhs(t + h/2, u + h/2*a1[0], v + h/2*a1[1], k); c1 = rhs(t + h/2, u + h/2*b1[0], v + h/2*b1[1], k); d1 = rhs(t + h, u + h*c1[0], v + h*c1[1], k); u += h/6*(a1[0] + 2*b1[0] + 2*c1[0] + d1[0]); v += h/6*(a1[1] + 2*b1[1] + 2*c1[1] + d1[1])
        ex.append(u)
    return num, np.array(ex), T*np.exp(-lna).mean()
u1, x1, r1 = waves(1.); u2, x2, r2 = waves(-1.); gr = np.diff(np.log(np.abs(u2)))
check('c^2 > 0: waves on a homogeneous record stay bounded and obey the wave equation', np.abs(u1).max() <= 1 and np.abs(u1 - x1).max() < 2e-3, 'deviation %.0e' % np.abs(u1 - x1).max())
check('c^2 < 0: they grow like exp(k t/a), so no evolution depends smoothly on the record', np.abs(u2/x2 - 1).max() < 5e-3 and gr[-1] > .9*r2 and (np.diff(gr) > 0).all(), 'growth at k = 6: %.1f; per wave number %.2f, limit %.2f' % (u2[-1], gr[-1], r2))
def sound(kind, G, ks=(1, 2, 3, 4, 5, 6), Ts=.4, amp=1e-8, st=16):
    """waves of density of the clocks on a homogeneous record with rho = nu^G, clocks at rest, no other matter: amplitude at time Ts from the run and from the linear equations"""
    kap, Lam = .7, .28; L = law(a=[1.4, -.7, 0., -1/1.4, .4], s=[1.1, 1/1.1], e=[1.7, 1/1.7, .6, 1/.6]); one = np.ones((n,)*3); I3 = np.eye(3)[:, :, None, None, None]*one; zv = np.zeros((3, n, n, n)); w = sum(np.cos(k*o.XG[2]) for k in ks)
    rec = lambda a: (lambda f_: [f_*I3, -np.sqrt(f_)*I3, 0*one, 0*one, zv, zv])(1 + a*w); val = lambda x: (lambda q_: [f_(q_[2], q_[5], q_[1], 1.)*one for f_ in FN[kind]] + [q_[1], q_[2]])(parts(x, L)); nu_ = lambda x: (lambda v_: -v_[0]/v_[4])(val(x))
    a, b = rec(amp), rec(0.); r0 = nu_(a)/nu_(b) - 1; bg = [b]
    for i in range(2*st): b = run(b, Ts/(2*st)*one, L, kind, 1., 1); bg.append(b)
    a = run(a, Ts*one, L, kind, 1., st); jm = size(sum(momentum_density(a))); r1 = nu_(a)/nu_(b) - 1; amp_ = lambda r_, k: (r_*np.cos(k*o.XG[2])).mean(); num = np.array([amp_(r1, k)/amp_(r0, k) for k in ks])
    ts = np.linspace(0, Ts, 2*st + 1); at0 = lambda f_: f_[0, 0, 0]; fit = lambda v_: np.polyfit(ts, v_, 8); vb = [val(x) for x in bg]; la = fit([np.log(x[0][0, 0, 0, 0, 0])/2 for x in bg]); lN = fit([at0(v_[1]) for v_ in vb]); lr = fit([-at0(v_[5]/v_[4]) for v_ in vb]); c_ = G - 1; ex = []
    for k in ks:
        def rhs(t, u_, v_): N_ = np.polyval(lN, t); th = 3*np.polyval(np.polyder(la), t)/N_; r_ = np.polyval(lr, t); K0 = -th**2/3 - kap/2*(1 + 3*c_)*r_ + Lam; return -N_*v_ + th*c_*N_*u_, -u_*(c_*N_*K0 + .5*kap*N_*(1 + c_)*r_*(1 + 3*c_)) - 2/3*N_*th*v_ + (k*np.exp(-np.polyval(la, t)))**2*c_*N_*u_
        u_, v_, h_ = 1., 0., Ts/2000
        for i in range(2000):
            t = i*h_; a1 = rhs(t, u_, v_); b1 = rhs(t + h_/2, u_ + h_/2*a1[0], v_ + h_/2*a1[1]); c1 = rhs(t + h_/2, u_ + h_/2*b1[0], v_ + h_/2*b1[1]); d1 = rhs(t + h_, u_ + h_*c1[0], v_ + h_*c1[1]); u_ += h_/6*(a1[0] + 2*b1[0] + 2*c1[0] + d1[0]); v_ += h_/6*(a1[1] + 2*b1[1] + 2*c1[1] + d1[1])
        ex.append(u_)
    return num, np.array(ex), jm
w1, w2, w3 = sound('radiation', 4/3), sound('stiff fluid (massless scalar)', 2.), sound('pressure -rho/2', .5)
check('sound among the clocks (radiation, stiff fluid) follows the linear equations with c_s^2 = dP/drho and stays bounded', all(np.abs(q_[0] - q_[1]).max() < 2e-3 and np.abs(q_[0]).max() < 2 and q_[2] < 1e-6 for q_ in (w1, w2)), 'deviation %.0e, %.0e' % tuple(np.abs(q_[0] - q_[1]).max() for q_ in (w1, w2)))
check('c_s^2 = -1/2: density waves grow the faster the shorter they are, so no evolution depends smoothly on the record', np.abs(w3[0]/w3[1] - 1).max() < .02 and (np.diff(np.log(w3[0])) > .2).all() and w3[0][-1] > 4, 'growth at k = 1..6: ' + ' '.join('%.2f' % q_ for q_ in w3[0]))
kr = sp.symbols('k'); Hc = sp.Function('H')(y); check('a clock at rest with weight needs c^2 != 0', sp.simplify((2*sp.diff(Hc, y)*(Hc - 2*y*sp.diff(Hc, y))).subs(Hc, kr*sp.sqrt(y)).doit()) == 0 and sp.limit(kr*sp.sqrt(y), y, 0) == 0)
_e, _y, _s, _l = sp.symbols('e y s l', positive=True); _H = _e*sp.sqrt(_y)/_s; _Hy = sp.diff(_H, _y)
check('degenerate case c^2 = 0: H = e sqrt(y)/sqrt(q) is an admitted clock energy, satisfies (7.2), has no weight at rest, and its form of events is degenerate', sp.simplify(2*_Hy*(_H - 2*_y*_Hy)) == 0 and sp.simplify(_H.subs({_e: _l*_e, _y: _l**2*_y, _s: _l*_s}, simultaneous=True) - _l*_H) == 0 and sp.simplify(2*_H*_Hy - 4*_y*_Hy**2) == 0 and _H.subs(_y, 0) == 0)
print('spacetime.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
