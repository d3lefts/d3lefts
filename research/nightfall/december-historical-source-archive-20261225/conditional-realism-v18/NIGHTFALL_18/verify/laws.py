#!/usr/bin/env python3
"""Sections 6 and 7 for laws of any form.

Part 1  Theorem 6.5.  The closing relation is linear in the Lagrangian density L(q, dq, ddq, ...; v), v = rate of change of q:
            int( n D_qL[m v] - m D_qL[n v] ) + 2 c^2 int( n DDm - m DDn )_kl dL/dv_kl = 0   for all q, v, n, m.
        The laws that close within the span of any list of terms are therefore a null space, which is computed for forty terms.
Part 2  The algebra of Propositions 6.2, 6.4 and Theorems 6.5, 7.1, 7.2 for every clock energy.
Part 3  Theorem 7.1 on curved spaces with matter for energy densities outside the class of (6.3).  The equations of motion are obtained by
        reverse-mode differentiation of the energy, so no formula of the paper enters except (7.3), which is what is tested.
Every part contains laws that must fail.  With dust clocks the evolution of the law with curvature coupling amplifies short waves on finer
grids, so the three processes at the end use the stiff fluid as clocks."""
import itertools as it, numpy as np, os, sympy as sp, sys
ok = bad = 0
def check(name, c, note=''):
    global ok, bad
    ok += bool(c); bad += not c; print(('PASS ' if c else 'FAIL ') + name + (' [' + note + ']' if note else ''), flush=True)
def grid(m):
    global n, KS, dV, XG
    n = m; k = np.fft.fftfreq(n, 1/n); k[n//2] = 0; KS = [1j*k[:, None, None], 1j*k[None, :, None], 1j*k[None, None, :]]; dV = (2*np.pi/n)**3; XG = np.meshgrid(*[2*np.pi*np.arange(n)/n]*3, indexing='ij')
def D_(f): F = np.fft.fftn(f, axes=(-3, -2, -1)); return np.stack([np.fft.ifftn(K*F, axes=(-3, -2, -1)).real for K in KS])
ein = lambda s, *a: np.einsum(s, *a, optimize=len(a) > 2); size = lambda t: float(np.abs(t).max()); sym = lambda t: .5*(t + np.swapaxes(t, 0, 1)); I3 = np.eye(3)[:, :, None, None, None]
MODES = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, 1)]
def smooth(a, shape=()):
    out = np.zeros(shape + (n,)*3)
    for ix in np.ndindex(*shape): out[ix] = a/2.5*sum(rng.normal()*np.cos(sum(m[i]*XG[i] for i in range(3)) + rng.uniform(0, 2*np.pi)) for m in MODES)
    return out

# ---------- Part 1: which laws of geometry close? ----------
dc = lambda f: D_(f.real) + 1j*D_(f.imag) if np.iscomplexobj(f) else D_(f)
def inv3(q):
    a, b, c, e, f, g = q[0, 0], q[0, 1], q[0, 2], q[1, 1], q[1, 2], q[2, 2]; det = a*(e*g - f*f) - b*(b*g - f*c) + c*(b*f - e*c)
    return np.array([[e*g - f*f, c*f - b*g, b*f - c*e], [c*f - b*g, a*g - c*c, b*c - a*f], [b*f - c*e, b*c - a*f, a*e - b*b]])/det, np.sqrt(det)
def geo(q):
    qi, s = inv3(q); dq = dc(q); low = .5*(ein('jik...->ijk...', dq) + ein('kij...->ijk...', dq) - dq); G = ein('il...,ljk...->ijk...', qi, low); dG = dc(G)
    Ric = sym(ein('iijk...->jk...', dG) - ein('kiji...->jk...', dG) + ein('iil...,ljk...->jk...', G, G) - ein('ikl...,lji...->jk...', G, G)); return qi, s, G, Ric, ein('ij...,ij...->...', qi, Ric)
hess = lambda f, G: (lambda D: np.stack([dc(D[i]) for i in range(3)]) - ein('kij...,k...->ij...', G, D))(dc(f))
cov2 = lambda T, G: dc(T) - ein('lki...,lj...->kij...', G, T) - ein('lkj...,il...->kij...', G, T)                                         # nabla_k T_ij
cov3 = lambda T, G: dc(T) - ein('mlk...,mij...->lkij...', G, T) - ein('mli...,kmj...->lkij...', G, T) - ein('mlj...,kim...->lkij...', G, T)
eps3 = np.zeros((3, 3, 3)); eps3[0, 1, 2] = eps3[1, 2, 0] = eps3[2, 0, 1] = 1; eps3[0, 2, 1] = eps3[2, 1, 0] = eps3[1, 0, 2] = -1
def terms(q, v):
    qi, s, G, Ric, R = geo(q); mx = lambda t: ein('ia...,aj...->ij...', qi, t); V, M = mx(v), mx(Ric); mul = lambda a, b: ein('ij...,jk...->ik...', a, b); tr = lambda a: ein('ii...->...', a); V2, M2 = mul(V, V), mul(M, M)
    t1, t2, t3, rv, r2 = tr(V), tr(V2), tr(mul(V2, V)), tr(mul(M, V)), tr(M2); H = hess(R, G); lapR = ein('ij...,ij...->...', qi, H); vu = ein('ia...,aj...->ij...', V, qi); dot = lambda a, b: ein('ij...,ij...->...', a, b)
    lapRic = ein('lk...,lkij...->ij...', qi, cov3(cov2(Ric, G), G)); dR = dc(R); Cot = ein('ikl,klj...->ij...', eps3, cov2(Ric - .25*R*q, G))/s; Cot = ein('ij...,ja...->ia...', Cot, qi)
    o = {'1': 1 + 0*R, 'R': R, 'R^2': R*R, 'Ric^2': r2, 'lap R': lapR, '(dR)^2': ein('ij...,i...,j...->...', qi, dR, dR), 'R^3': R**3, 'v^2': t1**2, 'v.v': t2, 'R v^2': R*t1**2, 'R v.v': R*t2, 'Ric.v v': rv*t1, 'Ric.v.v': tr(mul(M, V2)),
         'v^4': t1**4, 'v^2 v.v': t1**2*t2, '(v.v)^2': t2**2, 'v v.v.v': t1*t3, 'v': t1, 'R v': R*t1, 'Ric.v': rv, 'v^3': t1**3, 'v v.v': t1*t2, 'v.v.v': t3, 'Cotton.v': dot(sym(Cot), v), 'DDR.v': dot(H, vu), 'lapR v': lapR*t1, 'lapRic.v': dot(lapRic, vu),
         'R^2 v': R*R*t1, 'R Ric.v': R*rv, 'Ric.Ric.v': tr(mul(M2, V)), 'Ric^2 v': r2*t1, 'Ric.v v.v': rv*t2, 'sqrt(1+v.v)': np.sqrt(1 + t2), 'sqrt(1+v^2)': np.sqrt(1 + t1**2), 'exp v': np.exp(t1), 'R sqrt(1+v.v)': R*np.sqrt(1 + t2),
         'cos v.v': np.cos(t2), 'sqrt(3+R)': np.sqrt(3 + R), 'v.v sqrt(3+R)': t2*np.sqrt(3 + R), 'exp(R/5+v.v)': np.exp(R/5 + t2)}
    return {a: s*b for a, b in o.items()}, G
def relation():
    """for one random space, rate and pair of advances: the two parts of the relation for every term (complex-step derivatives)"""
    q = sym(smooth(.06, (3, 3))) + np.diag([1., 1.1, .95])[:, :, None, None, None]; v = sym(smooth(.5, (3, 3))) + .3*sym(rng.normal(size=(3, 3)))[:, :, None, None, None]; N, M = smooth(1.) + rng.normal(), smooth(1.) + rng.normal(); h = 1e-30
    Lm, G = terms(q + 1j*h*M*v, v); Ln, _ = terms(q + 1j*h*N*v, v); G = G.real; dL, _ = terms(q, v + 1j*h*(N*hess(M, G) - M*hess(N, G)))
    return [dV*np.sum(N*Lm[a].imag - M*Ln[a].imag)/h for a in Lm], [2*dV*np.sum(dL[a].imag)/h for a in Lm]
grid(16); rng = np.random.default_rng(5); NAMES = list(terms(1.*I3*np.ones((n,)*3), 0*I3*np.ones((n,)*3))[0]); A_, B_ = (np.array(t) for t in zip(*[relation() for _ in range(64)])); at = {a: i for i, a in enumerate(NAMES)}
vec = lambda **k: sum(c*np.eye(len(NAMES))[at[a]] for a, c in k['d'].items())
renaming = [vec(d={'v': 1}), vec(d={'R v': .5, 'Ric.v': -1}), vec(d={'Cotton.v': 1}), vec(d={'DDR.v': 2, 'lapR v': -2, 'R Ric.v': -2, 'R^2 v': .5}), vec(d={'DDR.v': 1, 'lapRic.v': -1, 'lapR v': -.5, 'Ric.Ric.v': 4, 'R Ric.v': -3, 'Ric^2 v': -1.5, 'R^2 v': 1.})]      # v.dF/dq
def closing(c2):
    A = A_ + c2*B_; sc = np.linalg.norm(A, axis=0); sc = np.where(sc < 1e-9, 1, sc); S = np.linalg.svd(A/sc)[1]; k = int((S < 1e-8*S[0]).sum()); return A, k, (S[len(S) - k - 1] if k < len(S) else 0), S[len(S) - k:].max()
for c2 in (1., -.7):
    A, k, gap, res = closing(c2); known = [vec(d={'1': 1}), vec(d={'R': 1, 'v.v': 1/(4*c2), 'v^2': -1/(4*c2)})] + renaming; r = max(np.abs(A@x).max()/np.abs(A).max() for x in known)
    check('forty terms, c^2 = %+.1f: the laws that close are the cosmological constant, Einstein, and five renamings of the momentum' % c2, k == 7 and r < 1e-11 and np.linalg.matrix_rank(np.array(known)) == 7 and gap > 1e-7, 'dimension %d, next singular value %.0e against %.0e' % (k, gap, res))
A, k, gap, res = closing(0.); local = [a for a in NAMES if not any(w in a for w in ('R', 'C'))]
check('c^2 = 0: every term without derivatives of the metric closes, and otherwise only renamings', k == len(local) + 4 and max(np.abs(A[:, at[a]]).max() for a in local) < 1e-11*np.abs(A).max(), 'dimension %d = %d + 4' % (k, len(local)))
A = closing(1.)[0]; wrong = {'curvature squared': {'R^2': 1}, 'kinetic coefficient 1/3': {'R': 1, 'v.v': 1/4, 'v^2': -1/12}, 'fourth powers of the rate': {'(v.v)^2': 1}, 'square root of the rate': {'sqrt(1+v.v)': 1}, 'curvature times rate, not a gradient': {'Ric.v': 1}}
check('laws that do not close: ' + ', '.join(wrong), min(np.abs(A@vec(d=w)).max() for w in wrong.values()) > 1e-3)
def second_variation(key, c2=1.3, h=1e-30):
    """(6.13) for any L: the second variation of (6.12) in directions w, u of v, against the integral of u times the two sides of (6.13); int a.R[b] = int a.J[b] - b.J[a]"""
    q = sym(smooth(.06, (3, 3))) + np.diag([1., 1.1, .95])[:, :, None, None, None]; v = sym(smooth(.5, (3, 3))); w1, u1 = sym(smooth(.6, (3, 3))), sym(smooth(.6, (3, 3))); N, M = smooth(1.) + .7, smooth(1.) - .4; G = geo(q)[2]; S = N*hess(M, G) - M*hess(N, G)
    L = lambda q, v: terms(q, v)[0][key]; Dq = lambda x: lambda z: L(q + 1j*h*x, z).imag/h; P = lambda z: L(q, z + 1j*h*S).imag/h; rich = lambda c, d: (4*c(d) - c(2*d))/3
    d1 = lambda g, a: rich(lambda t: (g(v + t*a) - g(v - t*a))/(2*t), 2e-3); d2 = lambda g, a, b: rich(lambda t: (g(v + t*(a + b)) - g(v + t*(a - b)) - g(v - t*(a - b)) + g(v - t*(a + b)))/(4*t*t), 4e-3)
    R = lambda a, b: np.sum(d1(Dq(b), a)) - np.sum(d1(Dq(a), b)); left = d2(lambda z: np.sum(N*Dq(M*z)(z) - M*Dq(N*z)(z) + 2*c2*P(z)), w1, u1)
    right = R(N*u1, M*w1) - R(M*u1, N*w1) + np.sum(N*d2(Dq(M*v), w1, u1) - M*d2(Dq(N*v), w1, u1) + 2*c2*d2(P, w1, u1)); return abs(left - right)/abs(left)
sv = {k: second_variation(k) for k in ('exp(R/5+v.v)', 'Ric.v.v', 'lapRic.v', 'R sqrt(1+v.v)')}; check('the identity (6.13) behind step 1 of the proof holds for Lagrangians of any form', max(sv.values()) < 1e-6, ', '.join('%s %.0e' % x for x in sv.items()))
def four_forms(D):
    """Step 1 of the proof: dimension of the space of totally symmetric forms U[cd,kl,ij,ab] = S[Phi^(ij,ab)][cd,kl]; and whether S[Phi] determines Phi"""
    P = [(i, j) for i in range(D) for j in range(i, D)]; m = len(P); ix = {p: a for a, p in enumerate(P)}; I = np.eye(D); pr = lambda a, b: ix[(min(a, b), max(a, b))]; S = np.zeros((m, m, m))
    for a, (c, d) in enumerate(P):
        for b, (k, l) in enumerate(P):
            for x, y, t in ((c, d, -.5*I[k, l]), (k, l, -.5*I[c, d]), (c, k, .25*I[d, l]), (c, l, .25*I[d, k]), (d, k, .25*I[c, l]), (d, l, .25*I[c, k])): S[a, b, pr(x, y)] += t
    Q = {p: a for a, p in enumerate((i, j) for i in range(m) for j in range(i, m))}; var = lambda mn, i, j: mn*len(Q) + Q[(min(i, j), max(i, j))]; rows = set()
    for a, b, i, j in it.product(range(m), repeat=4):
        if a < i:
            r = np.zeros(m*len(Q))
            for mn in range(m): r[var(mn, i, j)] += S[a, b, mn]; r[var(mn, a, j)] -= S[i, b, mn]
            rows.add(tuple(r))
    M = np.array(list(rows)); return m*len(Q) - np.linalg.matrix_rank(M), np.linalg.matrix_rank(S.reshape(m*m, m)) == m
check('three dimensions of space: the symmetric form in four arguments vanishes, and it determines Phi; in two dimensions neither holds', four_forms(3) == (0, True) and four_forms(2)[0] > 0 and not four_forms(2)[1])

# ---------- Part 2: algebra for every clock energy H = s f(e/s, y/s^2) ----------
f, fu, fv, fuu, fuv, fvv, u, v, c2 = sp.symbols('f fu fv fuu fuv fvv u v c2'); Du = lambda t: sp.diff(t, u) + fu*sp.diff(t, f) + fuu*sp.diff(t, fu) + fuv*sp.diff(t, fv); Dv = lambda t: sp.diff(t, v) + fv*sp.diff(t, f) + fuv*sp.diff(t, fu) + fvv*sp.diff(t, fv)
gam = -2*fv*(f - 2*v*fv)/fu**2; tilt = lambda t, g: (2*(g*fu + u*fv) - 2*u*fv)*Du(t) + (2*(f - 2*v*fv) - 4*v*fv)*Dv(t); z0_ = lambda t: sp.simplify(sp.expand(t)) == 0                       # u = e/s, v = y/s^2; coefficients of j^k/s
check('a tilt changes H_y by -gamma_y H_e^2, so commuting advances need gamma_y = 0', z0_(tilt(fv, gam) - 2*fv*fv + Dv(gam)*fu**2))                                                   # H_y = fv/s, X s = 2 s H_y
Q = c2*fu**2 + 2*fv*(f - 2*v*fv); sol = sp.solve([Du(Q), Dv(Q)], [fuu, fvv], dict=True)[0]; red = lambda t: sp.simplify(sp.together(t.subs(sol)).subs(c2, sp.solve(Q, c2)[0])); P_, W_ = -(f - u*fu - 2*v*fv)/fu, -f/fu
check('with a constant c^2 the pressure -H_s/H_e and rho + P = -H/(s H_e) are the same on all instants', red(tilt(P_, c2)) == 0 and red(tilt(W_, c2)) == 0)
check('rho + P from the inertia: H_e/(2 s H_y) times 1 - v^2/c^2 is -H/(c^2 s H_e)', sp.simplify((fu/(2*fv)*(1 - 4*v*fv**2/(c2*fu**2)) - W_/c2)*2*c2*fu*fv - Q) == 0)
E_, y_, x_ = sp.symbols('E y x'); h_ = sp.Function('h'); Hd = E_*h_(y_/E_**2); r0 = lambda t: t.doit().subs(y_, 0).doit()
check('clocks with their own energy: at rest c^2 = E_0/m with 1/2m = dE/d(p^2) at fixed weight', sp.simplify(r0(-2*sp.diff(Hd, y_)*Hd/sp.diff(Hd, E_)**2) - 2*(-E_)*r0(sp.diff(Hd, y_)/sp.diff(Hd, E_))) == 0)
gf = lambda t: t**3/5 + t; Hr = -sp.sqrt(E_**2 - y_); s_ = sp.symbols('s', positive=True); g1 = sp.diff(gf(x_), x_).subs(x_, E_/s_); check('without matter: a function of the energy density used in its place multiplies gamma by the square of its derivative', sp.simplify(-2*sp.diff(Hr, y_)*(Hr - 2*y_*sp.diff(Hr, y_))/(sp.diff(Hr, E_)/g1)**2 - g1**2) == 0)
An, gr, cc = sp.symbols('A g c', positive=True); Pf = sp.Function('P')((An**2 - cc**2*gr**2)/2); check('a scalar closes when its Lagrangian is any function of X = (rate^2 - c^2 |grad|^2)/2', sp.simplify((-sp.diff(Pf, gr)*An - cc**2*gr*sp.diff(Pf, An)).doit()) == 0 and sp.simplify(-sp.diff(An**4 - gr**2, gr)*An - gr*sp.diff(An**4 - gr**2, An)) != 0)

# ---------- Part 3: laws of any form, evolved ----------
class V:
    """an array that remembers how it was made, for reverse-mode differentiation"""
    tape = []
    def __init__(s, v, par=()): s.v = np.asarray(v, float); s.g = None; s.par = par; V.tape.append(s)
    def __add__(a, b): b = w(b); return V(a.v + b.v, ((a, lambda g: g), (b, lambda g: g)))
    __radd__ = __add__
    def __neg__(a): return V(-a.v, ((a, lambda g: -g),))
    def __sub__(a, b): return a + (-w(b))
    def __rsub__(a, b): return w(b) + (-a)
    def __mul__(a, b): b = w(b); return V(a.v*b.v, ((a, lambda g: g*b.v), (b, lambda g: g*a.v)))
    __rmul__ = __mul__
    def __truediv__(a, b): return a*w(b)**-1
    def __pow__(a, r): return V(a.v**r, ((a, lambda g: g*r*a.v**(r - 1)),))
w = lambda x: x if isinstance(x, V) else V(x)
def E(s, a, b):
    i, o = s.split('->'); x, y = i.split(','); a, b = w(a), w(b); f = lambda t: t + '...'
    return V(ein(f(x) + ',' + f(y) + '->' + f(o), a.v, b.v), ((a, lambda g: ein(f(o) + ',' + f(y) + '->' + f(x), g, b.v)), (b, lambda g: ein(f(o) + ',' + f(x) + '->' + f(y), g, a.v))))
def T(a, p): q = np.argsort(p); m = lambda t, r: np.transpose(t, tuple(r) + tuple(range(len(r), t.ndim))); return V(m(a.v, p), ((a, lambda g: m(g, q)),))
def tr(a): return V(ein('ii...->...', a.v), ((a, lambda g: ein('ij,...->ij...', np.eye(3), g)),))
def grad(a): return V(D_(a.v), ((a, lambda g: -sum(D_(g[i])[i] for i in range(3))),))
def sqrt(a): r = np.sqrt(a.v); return V(r, ((a, lambda g: .5*g/r),))
def backward(c, leaves):
    for t in V.tape: t.g = None
    c.g = np.ones_like(c.v)
    for t in reversed(V.tape):
        if t.g is not None:
            for p, f in t.par:
                h = f(t.g)
                while h.ndim > p.v.ndim: h = h.sum(0)
                p.g = h if p.g is None else p.g + h
    r = [np.zeros_like(x.v) if x.g is None else x.g for x in leaves]; V.tape.clear(); return r
def geometry(q):
    m = np.moveaxis(q.v, (0, 1), (-2, -1)); iv = np.moveaxis(np.linalg.inv(m), (-2, -1), (0, 1)); qi = V(iv, ((q, lambda g: -ein('ai...,ab...,bj...->ij...', iv, g, iv)),)); sv = np.sqrt(np.linalg.det(m)); s = V(sv, ((q, lambda g: .5*g*sv*iv),))
    dq = grad(q); G = E('il,ljk->ijk', qi, .5*(T(dq, (1, 0, 2)) + T(dq, (1, 2, 0)) - dq)); dG = grad(G); a = V(ein('iijk...->jk...', dG.v), ((dG, lambda g: ein('il,jk...->lijk...', np.eye(3), g)),))
    Ric = a - grad(tr(G)) + E('l,ljk->jk', tr(G), G) - E('ijl,lik->jk', G, G); return qi, s, Ric, tr(E('ij,jk->ik', qi, Ric))
def parts(z, law):
    """energy density, y, sqrt q, momentum density and the ingredients, from the record alone"""
    q, p, f, g = z; qi, s, Ric, R = geometry(q); df = grad(f); pm = E('ia,aj->ij', p, q); dpm = grad(E('ka,ai->ki', p, q)); div = V(ein('kki...->i...', dpm.v), ((dpm, lambda h: ein('kl,i...->kli...', np.eye(3), h)),))
    j = E('kl,ikl->i', p, grad(q)) - 2*div + g*df; X = dict(f=f, g=g, qi=qi, s=s, Ric=Ric, R=R, G2=E('i,i->', df, E('ij,j->i', qi, df)), pm=pm, t=tr(pm), pp=tr(E('ij,jk->ik', pm, pm))); e = law(X); return e, E('i,i->', j, E('ij,j->i', qi, j)), s, j, X
def lap(X, F): dv = grad(X['s']*E('ij,j->i', X['qi'], grad(F))); return V(ein('ii...->...', dv.v), ((dv, lambda g: ein('ij,...->ij...', np.eye(3), g)),))        # sqrt q times the Laplacian
K_, L_ = .7, .28; Uf = lambda f: .8*(.5*f**2 + .25*f**4); einstein = lambda X: K_*(2*X['pp'] - X['t']**2)/X['s'] + X['s']*(-1/(2*K_)*X['R'] + L_/K_); scalar = lambda X: .5*X['g']**2/X['s'] + X['s']*(.5*X['G2'] + Uf(X['f']))
born_infeld = lambda X, c=1.: X['s']/1.5*(sqrt((1 + 1.5*c*X['G2'])*(1 + 1.5*X['g']**2/X['s']**2)) - 1) + X['s']*Uf(X['f'])
def curvature_coupled(X, z=.6):
    """matter that feels curvature: Lagrangian sqrt(-h) [F(phi) R4 - (d phi)^2/2 - U - Lambda/kappa], F = (1 + z phi + z phi^2/2)/2 kappa"""
    f, s, t, g = X['f'], X['s'], X['t'], X['g']; F = (1 + z*f + .5*z*f**2)/(2*K_); F1 = z*(1 + f)/(2*K_); D = F + 3*F1**2
    return ((X['pp'] - t**2/3)/F - t**2/(6*D) - F1*t*g/D + .5*F*g**2/D)/s - s*F*X['R'] + 2*lap(X, F) + s*(.5*X['G2'] + Uf(f) + L_/K_)
def shifted(X, l=.15):
    """Einstein's law with p + l sqrt q (Ric - q R/2) in place of p: squares of the curvature, four derivatives of the metric"""
    P = X['pm'] + l*X['s']*(E('ia,aj->ij', X['qi'], X['Ric']) - .5*X['R']*I3); return K_*(2*tr(E('ij,jk->ik', P, P)) - tr(P)**2)/X['s'] + X['s']*(-1/(2*K_)*X['R'] + L_/K_) + scalar(X)
LAWS = {'Born-Infeld scalar': lambda X: einstein(X) + born_infeld(X), 'matter that feels curvature': curvature_coupled, 'four derivatives of the metric': shifted, 'Einstein and Klein-Gordon': lambda X: einstein(X) + scalar(X)}
WRONG = {'curvature squared added': lambda X: einstein(X) + scalar(X) + .05*X['s']*X['R']**2, 'fourth power of the momentum added': lambda X: einstein(X) + scalar(X) + .05*X['pp']**2/X['s']**3, 'Born-Infeld scalar with its own speed': lambda X: einstein(X) + born_infeld(X, 1.2),
         'curvature coupling without its partner terms': lambda X: einstein(X) + scalar(X) - .6*X['s']*(X['f'] + .5*X['f']**2)*X['R']/(2*K_), "a function of Einstein's energy, with matter": lambda X: einstein(X) + .1*einstein(X)**2/X['s'] + scalar(X),
         'Galilean matter': lambda X: einstein(X) + .5*(X['g'] + 1.5*X['s'])*X['G2'] + .5*X['g']**2/X['s'] + X['s']*Uf(X['f'])}
dust = lambda e, y, s, X: -sqrt(e**2 - y); stiff = lambda e, y, s, X: -sqrt(s*(sqrt(e**2 - y) - e)); rated = lambda e, y, s, X: -(1 + .4*X['f'])*sqrt(e**2 - y); bent = lambda e, y, s, X: -(1 + .1*X['R'])*sqrt(e**2 - y)
def flow(N, z, law, H=None):
    """Hamiltonian vector field of the integral of N H, or of N e"""
    zz = [V(x) for x in z]; e, y, s, j, X = parts(zz, law); c = e if H is None else H(e, y, s, X); gq, gp, gf_, gg = backward(V(c.v*N, ((c, lambda g: g*N),)), zz); return [sym(gp), -sym(gq), gg, -gf_]
def events(z, tau, law, H):
    """(7.3): the metric of events from the record at one instant"""
    e, y, s, j, X = parts([V(x) for x in z], law); y0 = V(y.v); h = H(V(e.v), y0, V(s.v), X); hv, jv = h.v, j.v; Hy = backward(h, [y0])[0]
    tt, N_, d = 2*hv*Hy, 2*Hy*jv, D_(tau); g = np.zeros((4, 4) + hv.shape); M = ein('i...,j...->ij...', d, N_)
    g[0, 0] = tt; g[0, 1:] = g[1:, 0] = N_ - tt*d; g[1:, 1:] = z[0] - M - np.swapaxes(M, 0, 1) + tt*ein('i...,j...->ij...', d, d); return g
step = lambda a, r, b: [u + r*v for u, v in zip(a, b)]
def order_defect(z, law, H, h=2e-4):
    a, b = flow(N, z, law, H), flow(M, z, law, H); D = lambda K, X: [(8*(p - q) - (r - s))/(12*h) for p, q, r, s in zip(*(flow(K, step(z, t, X), law, H) for t in (h, -h, 2*h, -2*h)))]; A, B = D(M, a), D(N, b); return max(size(u - v)/max(size(u), size(v)) for u, v in zip(A, B))
def tilt_defect(z, law, H, h=2e-4):
    """change of the metric of events, at events where the advance vanishes"""
    X = flow(S1, z, law, H); g = lambda r: events(step(z, r, X), tau + r*S1, law, H); d = (8*(g(h) - g(-h)) - (g(2*h) - g(-2*h)))/(12*h); return size(d[:, :, pl])
def run(z, N, law, H, k=6):
    for _ in range(k):
        a = flow(N, z, law, H); b = flow(N, step(z, .5/k, a), law, H); c = flow(N, step(z, .5/k, b), law, H); e = flow(N, step(z, 1/k, c), law, H); z = [u + (p + 2*q + 2*r + t)/(6*k) for u, p, q, r, t in zip(z, a, b, c, e)]
    return z
grid(int(os.environ.get('GRID', 20))); rng = np.random.default_rng(21); z0 = [sym(smooth(.03, (3, 3))) + np.diag([1., 1.1, .95])[:, :, None, None, None], .25*sym(smooth(.3, (3, 3))) + 1.1*I3, .1 + smooth(.12), .1 + smooth(.12)]
g1 = np.arange(n)*2*np.pi/n; S1 = np.sin(g1)[:, None, None]*(1 + .5*np.cos(g1)[None, :, None] + .4*np.sin(g1)[None, None, :]); pl = [0, n//2]; N, M = 1 + smooth(.3), 1 + smooth(.4); tau = smooth(.2); dz = [sym(smooth(.2, x.shape[:-3])) if x.ndim > 3 else smooth(.2) for x in z0]
def gradient_error(law, H):
    def C(t): r = V.tape.clear() or float(np.sum(N*(lambda q: H(*q[:3], q[4]))(parts([V(x) for x in step(z0, t, dz)], law)).v)); V.tape.clear(); return r
    X = flow(N, z0, law, H); a = sum(np.sum(-X[i + 1]*dz[i]) + np.sum(X[i]*dz[i + 1]) for i in (0, 2)); num = (C(1e-5) - C(-1e-5))/2e-5; return abs(a - num)/abs(num)
check('equations of motion obtained by differentiation agree with finite differences of the clock energies', max(gradient_error(l, H) for l in list(LAWS.values()) + list(WRONG.values()) for H in (dust, stiff)) < 1e-7)
xi = ein('ij...,j...->i...', np.moveaxis(np.linalg.inv(np.moveaxis(z0[0], (0, 1), (-2, -1))), (-2, -1), (0, 1)), N*D_(M) - M*D_(N)); J = dV*np.sum(xi*parts([V(x) for x in z0], LAWS['Einstein and Klein-Gordon'])[3].v); V.tape.clear()
def ratio(law): a, b = flow(N, z0, law), flow(M, z0, law); return dV*sum(np.sum(-a[i + 1]*b[i]) + np.sum(a[i]*b[i + 1]) for i in (0, 2))/J
r1, r2_ = {k: ratio(l) for k, l in LAWS.items()}, {k: ratio(l) for k, l in WRONG.items()}
check('the relation {E(n),E(m)} = J(xi) holds for four laws of different form', max(abs(r - 1) for r in r1.values()) < 1e-8, 'largest deviation %.0e' % max(abs(r - 1) for r in r1.values())); check('and fails for six others', min(abs(r - 1) for r in r2_.values()) > 5e-3, 'smallest deviation %.0e' % min(abs(r - 1) for r in r2_.values()))
rows = {}
for nm, l in LAWS.items():
    for hn, H in (('dust', dust), ('stiff fluid', stiff)): rows[nm, hn] = order_defect(z0, l, H), tilt_defect(z0, l, H); check('closure and one metric of events: %s, clocks: %s' % (nm, hn), rows[nm, hn][0] < 2e-4 and rows[nm, hn][1] < 2e-5, 'order leaves %.0e, metric of an event changes by %.0e' % rows[nm, hn])
for nm, l in WRONG.items(): rows[nm] = order_defect(z0, l, dust), tilt_defect(z0, l, dust); check('neither closure nor a metric of events: ' + nm, rows[nm][0] > 2e-2 and rows[nm][1] > 3e-4, 'order leaves %.0e, metric of an event changes by %.0e' % rows[nm])
law = LAWS['Born-Infeld scalar']; a, b = order_defect(z0, law, rated), tilt_defect(z0, law, rated); check('clocks whose rate depends on the matter at their place close as well', a < 2e-4 and b < 2e-5, '%.0e, %.0e' % (a, b))
a, b = order_defect(z0, law, bent), tilt_defect(z0, law, bent); check('clocks whose rate depends on the curvature do not', a > 2e-2 and b > 3e-4, '%.0e, %.0e' % (a, b))
eps = .06; tA = eps*(1 + smooth(.4)); tB = tA + eps*S1; tC = tA - .7*eps*S1; spread = {}
for nm, l in [*LAWS.items()][:3] + [*WRONG.items()][:2]:
    rs = [(run(z0, tA, l, stiff), tA), (run(z0, tB, l, stiff), tB), (run(run(z0, .5*eps*np.ones_like(tA), l, stiff), tC - .5*eps, l, stiff), tC)]; G = [events(r, t, l, stiff)[:, :, pl] for r, t in rs]; ev = np.linalg.eigvalsh(np.moveaxis(G[0], (0, 1), (-2, -1)))
    spread[nm] = max(size(G[0] - G[1]), size(G[0] - G[2])), max(size(rs[0][0][0][:, :, pl] - r[0][0][:, :, pl]) for r in rs[1:]), (ev[..., 0] < 0).all() and (ev[..., 1] > 0).all()
check('evolved along three processes: one Lorentzian metric at common events for three laws outside the class', all(spread[k][0] < 2e-5 and spread[k][1] > 5e-3 and spread[k][2] for k in [*LAWS][:3]), '; '.join('%s %.0e, lengths differ by %.0e' % (k, *spread[k][:2]) for k in [*LAWS][:3]))
check('and none for two others', all(spread[k][0] > 3e-4 for k in [*WRONG][:2]), '; '.join('%s %.0e' % (k, spread[k][0]) for k in [*WRONG][:2]))
print('laws.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
