#!/usr/bin/env python3
"""Checks of Sections 13 and 15: why the metric is not classical, and what a classical metric would show. Uses numpy, scipy, sympy and cvxpy."""
import numpy as np, itertools, sys, warnings, sympy as sp, cvxpy as cp
from scipy.linalg import expm
warnings.filterwarnings('ignore', message='Solution may be inaccurate'); rng = np.random.default_rng(11); ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + str(info) if info != '' else '')); ok += bool(cond); bad += (not cond)
low = lambda M: np.linalg.eigvalsh((M + M.conj().T)/2)[0]
def pt(M, dims, S):
    """partial transpose of the factors not in S"""
    n = len(dims); T = M.reshape(tuple(dims)*2); ax = list(range(2*n))
    for i in range(n):
        if i not in S: ax[i], ax[n+i] = n+i, i
    return T.transpose(ax).reshape(M.shape)

# ---------- Theorem 13.1: linear response of a classical variable that is sharp on eigenstates is random on superpositions ----------
def geometry(psi):  # distribution of a two-valued geometry that reads out the energy of a qubit
    return np.abs(psi)**2
plus = np.array([1, 1])/2**.5
check('a geometry that responds linearly to energy is sharp on eigenstates and random on superpositions', max(geometry(np.array([1, 0]))) == 1 and abs(max(geometry(plus)) - .5) < 1e-12)
v = [rng.normal(size=3) + 1j*rng.normal(size=3) for _ in range(300)]; v = [x/np.linalg.norm(x) for x in v]
def spread(E): return max(min(p, 1-p) for p in ((x.conj()@E@x).real for x in v))
q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j*rng.normal(size=(3, 3)))
check('only the effects 0 and 1 are sharp on every pure state', spread(np.zeros((3, 3))) < 1e-12 and spread(np.eye(3)) < 1e-12 and all(spread(q[:, :k]@q[:, :k].conj().T) > .3 for k in (1, 2)))

# ---------- Theorem 13.2: a classical variable p driven by S disturbs matter ----------
def positive(D0, D2, t=.3, Sa=1., Sb=-1.):  # exact solution for a two-level S; joint state must stay positive
    p = np.linspace(-12, 12, 4001); g = lambda c: np.exp(-(p + c*t)**2/(2*D2*t)); return np.min(g(Sa)*g(Sb) - (g((Sa+Sb)/2)*np.exp(-.5*D0*(Sa-Sb)**2*t))**2) >= -1e-14
check('response needs noise: joint state positive iff (noise of p)(noise of matter) >= 1/4', all(positive(.25/d*1.001, d) and not positive(.25/d*.999, d) for d in (.2, .5, 2.)))

# ---------- Theorem 13.4: the change X under a tilt, from the field equations with a general lapse ----------
s1, s2, b1, b2_, b3, b4 = sp.symbols('s1 s2 b1 b2 b3 b4', positive=True); X3 = sp.symbols('x1:4'); n_ = sp.Function('n')(*X3); fun = lambda s: sp.Function(s)(*X3); dd = sp.diff
ph, pi_, B3, P3 = fun('phi'), fun('pi'), [fun('B%d' % i) for i in range(3)], [fun('P%d' % i) for i in range(3)]; Fm = lambda i, j: dd(B3[j], X3[i]) - dd(B3[i], X3[j]); div = sum(dd(P3[i], X3[i]) for i in range(3))
dph = n_*s1*pi_; dpi = sum(dd(n_*s2*dd(ph, z), z) for z in X3); dB = [n_*b1*P3[i] - dd(n_*b4*div, X3[i]) for i in range(3)]; dP = [sum(dd(n_*b2_*Fm(j, i), X3[j]) for j in range(3)) - n_*b3*B3[i] for i in range(3)]
co = lambda e, k: sp.expand(e.doit()).coeff(dd(n_, X3[k])); z0 = lambda e: sp.simplify(e) == 0; dl = lambda i, j: int(i == j)
check('X is a boost for the scalar and the vector', all(z0(co(dph, k)) and z0(co(dpi, k) - s2*dd(ph, X3[k])) and z0(co(sum(dd(dP[i], X3[i]) for i in range(3)), k) + b3*B3[k]) and all(z0(co(dd(dph, X3[j]), k) - dl(j, k)*s1*pi_) and z0(co(dB[j], k) + dl(j, k)*b4*div)
      and z0(co(dP[j], k) - b2_*Fm(k, j)) and all(z0(co(dd(dB[j], X3[i]) - dd(dB[i], X3[j]), k) - b1*(dl(i, k)*P3[j] - dl(j, k)*P3[i])) for i in range(3)) for j in range(3)) for k in range(3)))
q3 = sp.symbols('d1:4'); pp, V0 = sp.symbols('pi V'); vt = sp.Matrix(3, 3, lambda i, j: sp.Symbol('v%d%d' % (min(i, j), max(i, j)))); Q3 = sp.Matrix(3, 3, lambda i, j: sp.Symbol('q%d%d' % (min(i, j), max(i, j)))); g3 = sp.Matrix(q3); rt = sp.sqrt(Q3.det())
E3 = s1*pp**2/(2*rt) + rt*(s2/2*(g3.T*Q3.inv()*g3)[0] + V0); Sv = sum((dd(E3, Q3[i, j])*vt[i, j]).subs({Q3[a, b]: dl(a, b) for a in range(3) for b in range(a, 3)}) for i in range(3) for j in range(i, 3))
check('no component of the stress is a scalar: X^k S(v) = -s1 s2 pi v^{kj} d_j phi', all(z0(dd(Sv, pp)*s2*q3[k] + dd(Sv, q3[k])*s1*pp + s1*s2*pp*sum(vt[k, j]*q3[j] for j in range(3))) for k in range(3)))
def closed_noise(X):  # all quadratic densities: positive noise matrix unchanged by every X, largest part outside the scalars
    m = len(X[0]); mon = [(a, b) for a in range(m) for b in range(a, m)]; ix = {v: i for i, v in enumerate(mon)}; A = []
    for M in X:
        a_ = np.zeros((len(mon),)*2)
        for (a, b), j in ix.items():
            for e in range(m): a_[ix[tuple(sorted((e, b)))], j] += M[e, a]; a_[ix[tuple(sorted((a, e)))], j] += M[e, b]
        A.append(a_)
    r = np.linalg.matrix_rank(np.vstack(A)); K = np.linalg.svd(np.vstack(A))[2][r:]; S = cp.Variable((len(mon),)*2, symmetric=True)
    return len(mon), len(K), cp.Problem(cp.Maximize(cp.trace((np.eye(len(mon)) - K.T@K)@S)), [S >> 0, cp.trace(S) == 1] + [a@S + S@a.T == 0 for a in A]).solve(solver=cp.CLARABEL)
Xs = [np.zeros((5, 5)) for _ in range(3)]; Xm = [np.zeros((6, 6)) for _ in range(3)]; eps = lambda i, j, k: (i-j)*(j-k)*(k-i)/2
for k in range(3):
    Xs[k][2+k, 1] = Xs[k][1, 2+k] = 1
    for j, l in itertools.product(range(3), repeat=2): Xm[k][3+l, j] += eps(k, j, l); Xm[k][j, 3+l] += eps(l, k, j)
for name, X in (('scalar field', Xs), ('Maxwell field', Xm)):
    N, sc, w = closed_noise(X); check(name + ': closed noise acts only through the scalars', w < 1e-6 and sc == 2, '%d quadratic densities, %d scalars, rest %.0e' % (N, sc, w))

# two orders of advance for the full nonlinear lapse, scalar field in one dimension, spectral accuracy
Nx = 256; xx = np.arange(Nx)*2*np.pi/Nx; kk = np.fft.fftfreq(Nx, 1/Nx)*1j; Dx = lambda f: np.fft.ifft(kk*np.fft.fft(f)).real; Int = lambda f: f.mean()*2*np.pi; mu2 = .7
smooth = lambda m=6: sum((rng.normal()*np.cos(j*xx) + rng.normal()*np.sin(j*xx))/(1+j) for j in range(m))
dens = {'stress': (lambda u, p, v: (-mu2*u, p, v), lambda u, p, v: 2*p*v), 'momentum': (lambda u, p, v: (0*u, v, p), lambda u, p, v: p*p + v*v), 'phi^2': (lambda u, p, v: (2*u, 0*u, 0*u), lambda u, p, v: 0*u), 'pi^2-phi_x^2': (lambda u, p, v: (0*u, 2*p, -2*v), lambda u, p, v: 0*u)}
kick = lambda g, f, h: f*g[1] - h*g[0] - Dx(h)*g[2]   # change of int(f phi + h pi) caused by a density with gradient g
def flow(F, S, e, k=4):
    for _ in range(k):
        a = F(S); b = F([S[i] + e/k/2*a[i] for i in (0, 1)]); c_ = F([S[i] + e/k/2*b[i] for i in (0, 1)]); d = F([S[i] + e/k*c_[i] for i in (0, 1)]); S = [S[i] + e/k/6*(a[i] + 2*b[i] + 2*c_[i] + d[i]) for i in (0, 1)]
    return S
def noise_after(l, n, m, F, S, e=1e-4):  # d/ds of the noise of advance m carried through advance n
    on = lambda S: (n*S[1], Dx(n*Dx(S[0])) - n*mu2*S[0]); ad = lambda F: (Dx(n*Dx(F[1])) - n*mu2*F[1], n*F[0]); D = lambda F, S: Int(m*kick(dens[l][0](S[0], S[1], Dx(S[0])), *F)**2)
    g = lambda e: D(F, flow(on, S, e)) - D(flow(ad, F, e), S); return (g(e) - g(-e))/(2*e)
def num_grad(F, u, p, v, e=1e-5): return tuple((F(*(a + e*(i == j) for j, a in enumerate((u, p, v)))) - F(*(a - e*(i == j) for j, a in enumerate((u, p, v)))))/(2*e) for i in range(3))
def orders(l):
    n, m = 2 + smooth(3)/3, 2 + smooth(3)/3; S = [smooth(), smooth()]; F = [smooth(), smooth()]; u, p = S; a = kick(dens[l][0](u, p, Dx(u)), *F); b = kick(num_grad(dens[l][1], u, p, Dx(u)), *F)
    size = Int(m*a*a); d = noise_after(l, n, m, F, S) - noise_after(l, m, n, F, S); return abs(d)/size, abs(d + Int((n*Dx(m) - m*Dx(n))*2*a*b))/size
R1 = {l: np.array([orders(l) for _ in range(6)]) for l in dens}
check('two orders of advance: noise in stress or momentum leaves the defect of Theorem 13.4(a)', all(R1[l][:, 1].max() < 1e-5 and R1[l][:, 0].max() > .1 for l in ('stress', 'momentum')), 'largest defect %.2f, deviation from the formula %.0e' % (R1['stress'][:, 0].max(), max(R1[l][:, 1].max() for l in ('stress', 'momentum'))))
check('two orders of advance: noise in scalars leaves none', all(R1[l][:, 0].max() < 1e-5 for l in ('phi^2', 'pi^2-phi_x^2')))

# ---------- Proposition 13.7: clocks with weight. One dimension, metric s^2, clocks with weight w and momentum J, equation of state rho' = nu^(G-1) ----------
def clock(w, J, s, G):       # lapse H_e = gamma/rho' and orthonormal shift H_e v per unit of the reading; v from J/(s w) = rho'(nu) gamma v, nu = w/(s gamma)
    c_ = J/(s*w); lo, hi = np.zeros(Nx), np.ones(Nx) - 1e-12; f = lambda v: (w/s*np.sqrt(1 - v*v))**(G-1)/np.sqrt(1 - v*v)*v
    for _ in range(60): mid = (lo + hi)/2; up_ = f(mid) < abs(c_); lo, hi = np.where(up_, mid, lo), np.where(up_, hi, mid)
    v = (lo + hi)/2
    for _ in range(3): d_ = (f(v + 1e-6) - f(v - 1e-6))/2e-6; v = v - (f(v) - abs(c_))/d_
    g = 1/np.sqrt(1 - v*v); He = g/(w/(s*g))**(G-1); return He, He*v*np.sign(c_)
wd = {'pi': lambda u, a, b: (0*u, 1 + 0*u, 0*u), 'stress': lambda u, a, b: (0*u, a, b), 'momentum': lambda u, a, b: (0*u, b, a), 'phi^2': lambda u, a, b: (2*u, 0*u, 0*u), 'a^2-b^2': lambda u, a, b: (0*u, 2*a, -2*b)}  # gradients of the scalars F in l = s^(1/2) F(phi, a, b), a = pi/s, b = phi_x/s
def wkick(g, F, S): f, h = F; sq_ = np.sqrt(S[2]); return f*g[1]/sq_ - h*sq_*g[0] - Dx(h)*g[2]/sq_
def wflow(F, S, e, k=3):
    for _ in range(k):
        a = F(S); b = F([u + e/k/2*v for u, v in zip(S, a)]); c_ = F([u + e/k/2*v for u, v in zip(S, b)]); d = F([u + e/k*v for u, v in zip(S, c_)]); S = [u + e/k/6*(p + 2*q_ + 2*r_ + t) for u, p, q_, r_, t in zip(S, a, b, c_, d)]
    return S
def weighted(l, G):
    K = smooth(3); S = [smooth(4), smooth(4), 1.3 + .1*smooth(3), .25*smooth(3), 1.4 + .1*smooth(3)]; F = [smooth(4), smooth(4)]; n, m = 1.5 + smooth(3)/5, 1.5 + smooth(3)/5; jet = lambda S: (S[0], S[1]/S[2], Dx(S[0])/S[2])
    def on(n, S): ph, pi, s, J, w = S; He, Hv = clock(w, J, s, G); N, et = n*He, n*Hv/s; return [N*pi/s + et*Dx(ph), Dx(N*Dx(ph)/s) - N*s*mu2*ph + Dx(et*pi), N*K*s + Dx(et*s), -w*Dx(n), 0*w]
    def ad(n, F, S): f, h = F; ph, pi, s, J, w = S; He, Hv = clock(w, J, s, G); N, et = n*He, n*Hv/s; return [-Dx(et*f) + Dx(N*Dx(h)/s) - N*s*mu2*h, f*N/s - et*Dx(h)]
    Dn = lambda m, F, S: Int(m*clock(S[4], S[3], S[2], G)[0]*wkick(wd[l](*jet(S)), F, S)**2)
    def carried(n, m, e=2e-3): g = lambda e: Dn(m, F, wflow(lambda T: on(n, T), S, e)) - Dn(m, wflow(lambda W: ad(n, W, S), F, e), S); return (8*(g(e) - g(-e)) - g(2*e) + g(-2*e))/(12*e)
    d = carried(n, m) - carried(m, n); u, a, b = jet(S); X_ = lambda u, a, b: wd[l](u, a, b)[1]*b + wd[l](u, a, b)[2]*a; two = 2*wkick(wd[l](u, a, b), F, S)*wkick(num_grad(X_, u, a, b), F, S)/S[2]; z = n*Dx(m) - m*Dx(n)
    He = clock(S[4], S[3], S[2], G)[0]; size = Dn(m, F, S); return abs(d)/size, abs(d + Int(He**2*z*two))/size, abs(d + Int(z*two))/size
Rw = {(l, G): np.array([weighted(l, G) for _ in range(3)]) for l in wd for G in (1., 4/3, 2.)}; un = ('pi', 'stress', 'momentum'); sc_ = ('phi^2', 'a^2-b^2')
check('clocks with weight (dust, radiation, stiff fluid): the defect is that of ideal clocks times H_e^2', all(R[:, 1].max() < 2e-5 for (l, G), R in Rw.items() if l in un) and all(max(R[:, 0].max() for (l, g_), R in Rw.items() if l in un and g_ == G) > 5e-3 for G in (1., 4/3, 2.)), 'largest defect %.3f, deviation %.0e, without the factor %.0e' % tuple(max(R[:, i].max() for (l, G), R in Rw.items() if l in un) for i in (0, 1, 2)))
check('clocks with weight: noise in scalars leaves none', all(R[:, 0].max() < 2e-5 for (l, G), R in Rw.items() if l in sc_))

# ---------- Theorem 13.5: empty space keeps the momentum (tilt) x (heat) ----------
def vacuum_orders(N, a, rad, mu=1., g=1.):
    X = (np.arange(N) - N//2)*a; I_ = np.eye(N); D = (np.roll(I_, 1, 1) - I_)/a; ev, U = np.linalg.eigh(D.T@D + mu**2*I_); w = np.sqrt(ev); Z = np.zeros((N, N)); G0 = np.block([[U@np.diag(1/(2*w))@U.T/a, Z], [Z, U@np.diag(w/2)@U.T/a]])
    gk = np.exp(-((X[:, None] - X[None] + N*a/2) % (N*a) - N*a/2)**2/(2*rad**2)); gk /= gk[:, N//2].sum()*a
    A = lambda m: np.block([[Z, np.diag(m)], [-(D.T@np.diag((m + np.roll(m, -1))/2)@D) - mu**2*np.diag(m), Z]]); lin = lambda m, G: A(m)@G + G@A(m).T; S = lambda m: np.block([[Z, Z], [Z, g*a*(gk*m[None])@gk.T]])
    k = 2*np.pi/(N*a); one, m = np.ones(N), 1 + .3*np.sin(k*X); tilt = .3*k*np.cos(k*X); C = lin(m, S(one)) - lin(one, S(m)); Dc = (np.roll(I_, 1, 1) - np.roll(I_, -1, 1))/(2*a)
    mom = -np.diag(C[N:, :N]@Dc.T); fit = (mom@tilt)/(tilt@tilt); return .5*g*(gk[N//2]**2).sum()*a, abs(fit), np.abs(mom - fit*tilt).max()/abs(fit*tilt).max()
W = [vacuum_orders(*a) for a in ((200, .1, .4), (400, .05, .4), (400, .05, .2))]
check('empty space: momentum left by the order = tilt x heat', abs(W[1][1]/W[1][0] - 1) < 2e-3 and all(abs(w[1]/w[0] - 1) < .02 and w[2] < 1e-9 for w in W), 'momentum/(tilt x heat) = ' + ', '.join('%.4f' % (w[1]/w[0]) for w in W))

def bounded_reading(N, a, rad, types, g, mu=1., eps=1.):
    """noise of strength g with jump operators int g(y-x) (c1 phi + c2 phi' + c3 pi + c4 phi'' + c5 pi'), one for each entry of types, in a window. Difference of two orders in the vacuum, exact in g,
    in the bounded reading sum_k [f(w+k) - f(w-k)] a_k^* a_k, f(p) = p/(eps+p): Hamiltonian-noise part, noise-noise part, and (tilt) x (boost derivative of the reading, averaged over the quanta produced)"""
    X = (np.arange(N) - N//2)*a; I_ = np.eye(N); D = (np.roll(I_, 1, 1) - I_)/a; k = 2*np.pi*np.fft.fftfreq(N, a); w = np.sqrt((2*np.sin(k*a/2)/a)**2 + mu**2); Z = np.zeros((N, N)); Lk = 2*np.pi/(N*a)
    ds = (X[:, None] - X[None] + N*a/2) % (N*a) - N*a/2; gk = np.exp(-ds**2/(2*rad**2)); gk /= gk[0].sum()*a; V = [np.vstack([(c1 + c2*ds/rad**2 + c4*(ds**2/rad**4 - 1/rad**2))*gk, (c3 + c5*ds/rad**2)*gk])*a for c1, c2, c3, c4, c5 in types]
    U = np.exp(1j*np.outer(X, k))/np.sqrt(N); S0 = np.block([[(U/(2*w))@U.conj().T, Z], [Z, (U*w/2)@U.conj().T]]).real/a; Om = np.block([[Z, I_], [-I_, Z]])/a; m, one, win = np.sin(Lk*X)/Lk, np.ones(N), np.exp(-(X/(N*a*.06))**4)
    ham = lambda m: np.block([[Z, np.diag(m)], [-(D.T@np.diag((m + np.roll(m, -1))/2)@D) - mu**2*np.diag(m), Z]]); lin = lambda A, C: A@C + C@A.T
    def noise(m): Y = g*a*sum((v.conj()*(m*win)[None])@v.T for v in V); return Om@Y.imag, Om@Y.real@Om.T      # friction, diffusion
    A1, Q1 = noise(m); A2, Q2 = noise(one); h1, h2 = ham(m), ham(one); f = lambda p: p/(eps + p); df = lambda p: eps*p/(eps + p)**2
    def read(C): ph, pp, pq = (a*np.einsum('xk,xy,yk->k', U.conj(), q_, U) for q_ in (C[:N, :N], C[N:, N:], C[:N, N:])); return (((w*ph + pp/w).real/2 - pq.imag)*(f(w + k) - f(w - k))).sum()
    mix = lin(h1, lin(A2, S0) + Q2) - lin(A2, lin(h1, S0)) - lin(h2, lin(A1, S0) + Q1) + lin(A1, lin(h2, S0)); nn = lin(A1, lin(A2, S0) + Q2) - lin(A2, lin(A1, S0) + Q1)
    rate = g*np.abs(np.fft.fft(np.fft.ifftshift(gk[N//2])*a))**2*sum(np.abs(c1 + 1j*k*c2 + 1j*w*c3 - k**2*c4 - k*w*c5)**2 for c1, c2, c3, c4, c5 in types)/(2*w)/(N*a); return read(mix), read(nn), (rate*(df(w + k) + df(w - k))).sum()*(win*np.cos(Lk*X)).sum()*a
Wb = [bounded_reading(240, .125, .6, *q_) for q_ in (([(1, 0, 0, 0, 0)], .1), ([(1, 0, .4j, 0, 0)], .1), ([(1, 0, .4j, 0, 0)], 5.), ([(1, .5, -.7j, 0, 0), (.3, -.8, .5j, 0, 0)], 5.))]
check('empty space: a bounded reading shows the order as predicted, without friction and with it, at small and large strength', all(abs(x/z - 1) < .02 and abs(y) < 1e-9*z and z > .001 for x, y, z in Wb), 'reading/prediction = ' + ', '.join('%.4f' % (x/z) for x, y, z in Wb))
Wi = [bounded_reading(240, .125, .6, [c_], 5.)[:2] for c_ in ((1, .5, -.4j, -.2, .1j), (1, .5j, -.4j, -.2, .3), (1, .5, .4j, -.6j, .5))]      # invariant under time reversal, under CPT, under neither
check('empty space: with friction, the part of second order in the noise is zero under time reversal or CPT, and not zero without them', max(abs(y/x) for x, y in Wi[:2]) < 1e-9 and abs(Wi[2][1]/Wi[2][0]) > .05, 'second-order part/first-order part = ' + ', '.join('%.1e' % abs(y/x) for x, y in Wi))

# ---------- Proposition 15.1: least heat ----------
def least(m1, m2, r):
    K = m1*m2/r**3*np.diag([2., -1, -1]); Z = np.zeros((3, 3)); A = np.block([[Z, K], [-K, Z]]); Wv = cp.Variable((6, 6), symmetric=True)
    return cp.Problem(cp.Minimize(cp.trace(np.diag([1/(2*m1)]*3 + [1/(2*m2)]*3)@Wv)), [cp.bmat([[Wv, -A], [A, Wv]]) >> 0]).solve(solver=cp.CLARABEL)/(4*np.sqrt(m1*m2)/r**3)
check('least heat of two masses is 4 hbar G sqrt(m1 m2)/r^3', all(abs(least(*a) - 1) < 1e-5 for a in ((1, 1, 1), (2, .3, 1.4), (5, 1, .7))))
def least_line(K):      # one direction: least W1 + W2 for mixed derivative K, in units of hbar
    Wv = cp.Variable((2, 2), symmetric=True); A = np.array([[0, K], [-K, 0.]]); return cp.Problem(cp.Minimize(cp.trace(Wv)), [cp.bmat([[Wv, -A], [A, Wv]]) >> 0]).solve(solver=cp.CLARABEL)
along, across = least_line(2.), least_line(1.)
check('equal masses: W1 + W2 >= 4 hbar G m^2/r^3 along the line of centres, the bound of Fabiano et al., and this is half of the heat', abs(along - 4) < 1e-5 and abs(along/(along + 2*across) - .5) < 1e-5, '%.5f' % along)
def pt_excess(W1, W2, K=1., t=1e-3):  # kinetic energy included; least symplectic eigenvalue of the partial transpose over squeezed product states
    H = np.array([[0, 1, 0, 0], [0, 0, -K, 0], [0, 0, 0, 1], [-K, 0, 0, 0.]]); N = np.diag([0, W1, 0, W2]); I_ = sum(expm(H*s)@N@expm(H*s).T for s in (np.arange(8) + .5)*t/8)*t/8; P = np.diag([1, 1, 1, -1]); Om = np.kron(np.eye(2), [[0, 1], [-1, 0]]); E = expm(H*t); zs = np.geomspace(.02, 50, 41)
    return min(np.abs(np.linalg.eigvals(1j*Om@P@(E@np.diag([a/2, 1/(2*a), b/2, 1/(2*b)])@E.T + I_)@P)).min() for a in zs for b in zs) - .5
check('moving masses entangle below W1 W2 = (hbar K)^2 and not above', pt_excess(2*1.02, .5*1.02) > -1e-9 and pt_excess(1.8, .45) < -1e-4)
def crystal(R=3, a=3.61e-10, m=63.546*1.66054e-27, Nq=1500):  # fcc, alternate layers; (hbar/m) x sum of singular values, per mass
    r = np.array([v for v in itertools.product(range(-2*R-1, 2*R+2), repeat=3) if sum(v) % 2 == 0 and v[2] % 2 and np.linalg.norm(v)/2 <= R])/2.; d = np.linalg.norm(r, axis=1); K = (3*np.einsum('ni,nj->nij', r, r) - d[:, None, None]**2*np.eye(3))/d[:, None, None]**5
    s = np.mean([np.linalg.svd(np.einsum('n,nij->ij', np.exp(1j*r@x), K), compute_uv=False).sum() for x in rng.uniform(0, 4*np.pi, (Nq, 3))]); return 1.054571817e-34*6.6743e-11/(2*a**3)*s
cu = crystal(); check('copper in alternate layers: at least 2e-15 W/kg', 2e-15 < cu < 2.5e-15, '%.2e W/kg' % cu)
def silicon(R=5, a=5.431e-10, Nq=1500):      # diamond lattice, its two sublattices
    g_ = np.arange(-2*R-2, 2*R+3); r = np.array([v for v in itertools.product(g_, repeat=3) if sum(v) % 2 == 0])/2. + .25; d = np.linalg.norm(r, axis=1); r, d = r[d <= R], d[d <= R]; K = (3*np.einsum('ni,nj->nij', r, r) - d[:, None, None]**2*np.eye(3))/d[:, None, None]**5
    s = np.mean([np.linalg.svd(np.einsum('n,nij->ij', np.exp(1j*r@x), K), compute_uv=False).sum() for x in rng.uniform(0, 4*np.pi, (Nq, 3))]); return 1.054571817e-34*6.6743e-11/(2*a**3)*s
si = silicon(); pairs = .6*si*2329*.5e-3/(2*186.5e-6*1.602176634e-19)*1e-6      # broken pairs per second and mm^2 of an aluminium film (2 x gap = 0.373 meV) on a chip of 0.5 mm that gives all its phonons to the film
check('silicon: at least 2.1e-15 W/kg, which breaks 25 Cooper pairs per second and mm^2 on a chip of 0.5 mm', 2.0e-15 < si < 2.2e-15 and 23 < pairs < 26, '%.2e W/kg, %.1f pairs' % (si, pairs))
def smeared(r0, L):      # simple cubic lattice of spacing 1, slabs of L layers in turn, attraction smeared with exp(-q^2 r0^2); heat per mass in units of hbar G
    Nk = 12; ks = (np.arange(Nk) + .5)/Nk*min(np.pi, 5/r0); per = 2*L; qz = 2*np.pi*np.arange(-150, 151)/per; z = np.arange(per); dz = z[:L][:, None] - z[L:][None]; out = 0.
    for kx, ky, kz in itertools.product(ks, ks, (np.arange(4) + .5)/4*2*np.pi/per):
        q3 = qz + kz; q2 = kx**2 + ky**2 + q3**2; Q_ = np.array([np.full_like(q3, kx), np.full_like(q3, ky), q3]); out += np.linalg.svd(np.einsum('abq,iq,jq,q->aibj', np.exp(1j*np.multiply.outer(dz, q3)), Q_, Q_, 4*np.pi/q2*np.exp(-q2*r0**2)/per).reshape(3*L, 3*L), compute_uv=False).sum()
    return out*((ks[1] - ks[0])/np.pi)**2/4/per
sm = [smeared(r0, L)*r0**3 for r0, L in ((1.5, 2), (2., 3), (3., 4))]
check('an attraction smeared over r0 leaves about 0.1 hbar G/r0^3, whatever the lattice', max(sm)/min(sm) < 1.05 and .1 < sm[0] < .2, ', '.join('%.3f' % x for x in sm))
few, now = 4.11e-11*4e6*2*750*162.5*.1, 1e-15/.233e-3/si      # unpaired electrons in the two pads of the qubit of [Lin]; heat now released by silicon, 1 fW in 0.233 g [Chang], in units of the bound
check('published numbers: about four unpaired electrons in the pads of the best qubit; silicon now releases two thousand times the bound', 3.5 < few < 4.5 and 1800 < now < 2200, '%.1f, %.0f' % (few, now))
check('redshift between two Josephson junctions 7.2 cm apart at 300 microvolt: 2.35e-21 V', abs(300e-6*9.8*.072/2.99792458e8**2/2.35e-21 - 1) < .01)

# ---------- Theorem 15.2: exact visibility region ----------
def edges(M, v1, v2, t1, t2):
    f = lambda s, t: np.exp(1j*s*t/2)
    return [M[0, 2] == v1*f(1, t1), M[1, 3] == v1*f(-1, t1), M[0, 1] == v2*f(1, t2), M[2, 3] == v2*f(-1, t2)]
def ptc(M):  # basis 00,01,10,11; transpose second factor
    return cp.bmat([[M[2*a+d, 2*c+b] for c in (0, 1) for d in (0, 1)] for a in (0, 1) for b in (0, 1)])
def best(t1, t2, v1=None, ppt=True):
    M = cp.Variable((4, 4), hermitian=True); a = cp.Variable()
    x, y = (a, a) if v1 is None else (v1, a)
    con = [M >> 0, cp.diag(M) == 1] + edges(M, x, y, t1, t2) + ([ptc(M) >> 0] if ppt else [])
    return cp.Problem(cp.Maximize(a), con).solve(solver=cp.CLARABEL)
def gap(v1, v2, t1, t2):
    a, b = v1*np.exp(1j*t1/2), v2*np.exp(1j*t2/2); return 2 - max(abs(a+b), abs(a+b.conjugate())) - max(abs(a-b), abs(a-b.conjugate()))
def weaker(v1, v2, t1, t2): return 2 - (v1+v2)*np.cos((t1-t2)/4) - abs(v1*np.exp(1j*t1/2) - v2*np.exp(-1j*t2/2))
def margin(v1, v2, t1, t2):  # largest least eigenvalue of M and its partial transpose over the two missing entries
    M = cp.Variable((4, 4), hermitian=True); s = cp.Variable(); E = np.eye(4)
    return cp.Problem(cp.Maximize(s), [cp.diag(M) == 1, M - s*E >> 0, ptc(M) - s*E >> 0] + edges(M, v1, v2, t1, t2)).solve(solver=cp.CLARABEL)
sym = lambda t: 1/(1+np.sin(t/2))
ths = [.05, .2, .5, 1., np.pi/2, 2.5, np.pi]; e = [best(t, t) - sym(t) for t in ths]
check('equal clocks: largest visibility is 1/(1+sin(theta/2)) (semidefinite program)', max(map(abs, e)) < 1e-5, ' '.join('%.1e' % x for x in e))
check('without the no-entanglement condition the visibility can be 1', all(best(t, t, ppt=False) > 1-1e-5 for t in ths))
agree = tot = yes = 0
for _ in range(300):
    v1, v2 = rng.uniform(.1, 1, 2); t1, t2 = rng.uniform(-2*np.pi, 2*np.pi, 2); g = gap(v1, v2, t1, t2)
    if abs(g) < 2e-3: continue
    tot += 1; yes += g > 0; agree += (margin(v1, v2, t1, t2) > 0) == (g > 0)
check('P + Q <= 2 decides the semidefinite program for unequal phases and visibilities', agree == tot and 50 < yes < tot - 50, '%d of %d, %d allowed' % (agree, tot, yes))
zz = np.sqrt(rng.uniform(0, 1, (100000, 2)))*np.exp(1j*rng.uniform(-np.pi, np.pi, (100000, 2))); aa, bb = zz.T
g1 = 2 - np.maximum(abs(aa + bb), abs(aa + bb.conj())) - np.maximum(abs(aa - bb), abs(aa - bb.conj())); g2 = np.sqrt((1 - aa.real**2)*(1 - bb.real**2)) - abs(aa.imag) - abs(bb.imag)
check('the region is |Im a| + |Im b| <= sqrt((1 - (Re a)^2)(1 - (Re b)^2))', ((g1 > 0) == (g2 > 0))[abs(g1) > 1e-9].all() and .2 < (g1 > 0).mean() < .8, '%d points' % len(aa))
def protocol(a, b):
    """Kraus operators of the protocol in the proof: one system is measured, the outcome is one bit, the other system gets a phase"""
    x, y = (a.real, b.real), (a.imag, b.imag); top = np.sqrt((1 - x[0]**2)*(1 - x[1]**2)); rest = (1 - (abs(y[0]) + abs(y[1]))/top)/4 if top else .25; K = []
    if not top and any(y):
        raise ValueError("An imaginary part is outside this degenerate region.")
    for who in (0, 1):               # who is measured; the other one acquires the imaginary part
        t, g = np.sqrt(1 - x[who]**2), np.arccos(x[1-who])
        for sg in (1, -1):
            pr = (max(sg*y[1-who], 0)/top if top else 0.) + rest
            for out in (1, -1): A_ = np.diag([np.sqrt((1 + out*t)/2), (-1. if x[who] < 0 else 1.)*np.sqrt((1 - out*t)/2)]); B_ = np.diag(np.exp(.5j*out*sg*g*np.array([1, -1]))); K.append(np.sqrt(pr)*(np.kron(A_, B_) if who == 0 else np.kron(B_, A_)))
    return K, rest
dev = low_ = 0; ins = [(a, b) for a, b, g in zip(aa, bb, g2) if g > 1e-6][:3000]
ins += [(0., 0.), (1., .6), (-1., 1.), (0., 1.j), (.25j, .6+.55j), (.6+.55j, -.25j)]
for a, b in ins:
    K, rest = protocol(a, b); M = sum(np.outer(np.diag(k), np.diag(k).conj()) for k in K); low_ = min(low_, rest); dev = max(dev, abs(M.diagonal() - 1).max(), abs(M[0, 2] - a), abs(M[1, 3] - a.conjugate()), abs(M[0, 1] - b), abs(M[2, 3] - b.conjugate()))
check('one measurement and one classical bit reach every point of the region', dev < 1e-10 and low_ > -1e-12, '%d points, deviation %.0e' % (len(ins), dev))
R = np.c_[rng.uniform(0, 1, (20000, 2)), rng.uniform(0, np.pi, (20000, 2))]; e = np.array([gap(*r) for r in R]); f = np.array([weaker(*r) for r in R])
check('an earlier necessary condition admits impossible data and excludes no possible ones', ((f >= 0) & (e < 0)).sum() > 50 and not ((f < -1e-12) & (e >= 0)).any(), '%d impossible points admitted' % ((f >= 0) & (e < 0)).sum())
check('common phase: product form (1-v1)(1-v2) >= v1 v2 sin^2(theta/2)', all((gap(v, w, t, t) >= 0) == ((1-v)*(1-w) >= v*w*np.sin(t/2)**2) for v, w, t in R[:5000, :3]))
other = lambda v, t: (1-v)/(1-v+v*np.sin(t/2)**2)
check('trade-off: v1 = 0.9 at phase 1 leaves v2 at most 0.33', abs(best(1., 1., v1=.9) - other(.9, 1.)) < 1e-5 and .32 < other(.9, 1.) < .33, '%.4f' % other(.9, 1.))
check('altered bounds with half or twice the phase fail', best(1., 1.) < sym(.5) - .1 and best(.5, .5) > sym(1.) + .1)

# ---------- Theorem 15.3: many clocks, noise matrix V (rates of time covariance), beta_ij = hbar G/(c^4 r_ij); units hbar=1 ----------
def anti(b, S): n = len(b); return np.array([[b[i, j]*((i in S) - (j in S)) for j in range(n)] for i in range(n)], float)
def choi(levels, V, b, t):
    z = np.array(list(itertools.product(*levels))); n = len(levels); d = z[:, None, :] - z[None, :, :]
    en = lambda x: sum(b[i, j]*x[..., i]*x[..., j] for i in range(n) for j in range(i+1, n))
    return np.exp(t*(1j*(en(z)[:, None] - en(z)[None, :]) - .5*np.einsum('abi,ij,abj->ab', d, V, d)))
cuts = lambda n: [S for k in range(1, n) for S in itertools.combinations(range(n), k) if 0 in S]
agree = 0; tot = 0; seen = set()
for trial in range(60):
    n = 2 + trial % 2; dims = [2 + (trial//2) % 2] + [2]*(n-1); levels = [np.sort(rng.uniform(-1, 1, d)) for d in dims]
    b = np.abs(rng.normal(size=(n, n))); b = np.triu(b, 1); b = b + b.T; a = rng.normal(size=(n, n)); V = a@a.T*rng.uniform(.1, 2.5)
    for S in cuts(n):
        m = low(V + 1j*anti(b, S))
        if abs(m) < .02: continue
        p = low(pt(choi(levels, V, b, 1e-3), dims, S)) > -1e-12
        tot += 1; agree += p == (m > 0); seen.add(m > 0)
check('noise matrix criterion V + iA_S >= 0 agrees with the partial transpose of the channel', agree == tot and seen == {True, False}, '%d of %d' % (agree, tot))
b2 = np.array([[0, 1.], [1, 0]]); L = [np.array([-.5, .5])]*2
check('two clocks at the threshold V1 V2 = beta^2 do not entangle; at 0.9 of it they do', low(pt(choi(L, np.diag([2, .5]), b2, 1.), [2, 2], (0,))) > -1e-12 and low(pt(choi(L, .9*np.diag([2, .5]), b2, .1), [2, 2], (0,))) < -1e-4)
big = 1e4; Vc = np.array([[big, np.sqrt(big**2-1)], [np.sqrt(big**2-1), big]])
check('two clocks alone: common noise makes their disagreement as small as one likes', low(Vc + 1j*anti(b2, (0,))) > -1e-9 and Vc[0, 0]+Vc[1, 1]-2*Vc[0, 1] < 2e-4)

# ---------- Theorem 15.4: clocks compared only with each other ----------
def betas(n):
    p = rng.normal(size=(n, 3)); r = np.linalg.norm(p[:, None]-p[None], axis=-1); np.fill_diagonal(r, 1); b = 1/r; np.fill_diagonal(b, 0); return b
def lift(C, D, b):  # the noise matrix V constructed in the proof
    n = len(b); T = np.vstack([D, np.ones(n)/n**.5]); lam = 0
    for S in cuts(n): W = T@anti(b, S)@T.T; a = W[:-1, -1]; lam = max(lam, (a@np.linalg.solve(C + 1j*W[:-1, :-1], a)).real)
    i = np.linalg.inv(T); return i@np.block([[C, np.zeros((n-1, 1))], [np.zeros((1, n-1)), np.array([[1.01*lam + 1e-6]])]])@i.T
good = []; neg = []
for trial in range(120):
    n = 2 + trial % 4; b = betas(n); D = np.eye(n)[:-1] - np.eye(n)[1:]; a = rng.normal(size=(n-1, n-1)); C = a@a.T + .2*np.eye(n-1); i = np.linalg.inv(np.linalg.cholesky(C))
    k = max(0, max(-low(i@(1j*D@anti(b, S)@D.T)@i.T) for S in cuts(n))) + 1e-9
    V = lift(1.02*k*C, D, b); s_ = np.abs(V).max(); good.append(np.abs(D@V@D.T - 1.02*k*C).max()/s_ < 1e-9 and min(low(V + 1j*anti(b, S)) for S in cuts(n)) > -1e-9*s_)
    if n > 2: neg.append(min(low(.98*k*C + 1j*D@anti(b, S)@D.T) for S in cuts(n)) < 0)
check('two to five clocks: the inside of the cone is realized by a finite noise matrix, the outside is excluded', all(good) and all(neg), '%d and %d cases' % (len(good), len(neg)))
D = np.array([[1, -1, 0], [0, 1, -1.]]); u = []; w = []
for _ in range(2000):
    b = betas(3); e = b[np.triu_indices(3, 1)]; B = e.max() - e.min(); a = rng.normal(size=(2, 2)); C = a@a.T; C *= B*rng.uniform(.5, 1.5)/np.sqrt(np.linalg.det(C))
    u.append((min(low(C + 1j*D@anti(b, S)@D.T) for S in cuts(3)) >= 0) == (np.linalg.det(C) >= B*B)); w.append(np.linalg.det(C) < B*B <= C[0, 0]*C[1, 1])
check('three clocks: the cone is det C >= B^2', all(u))
check('the product bound alone admits impossible correlated noise', sum(w) > 100, '%d of %d' % (sum(w), len(w)))
b = np.array([[0, 1, .5], [1, 0, 1], [.5, 1, 0]]); V = lift(.5*1.001*np.eye(2), D, b); C = D@V@D.T
check('clocks at distances 1, 1, 2: the product 1/2 is approached', min(low(V + 1j*anti(b, S)) for S in cuts(3)) > -1e-9 and 1 <= np.sqrt(C[0, 0]*C[1, 1])/.5 < 1.002)
check('an equilateral triangle gives no bound', max(np.abs(D@anti(np.ones((3, 3)) - np.eye(3), S)@D.T).max() for S in cuts(3)) == 0)

# ---------- Proposition 15.5: independent advances ----------
E2 = [np.array([-.5, .5])]*2; h = []; one = []
def adv(V1, V2, c1, s, t, u): return low(pt(choi(E2, s*V1 + t*V2, (s*c1 + t*(1-c1))*b2, u), [2, 2], (0,)))
for _ in range(600):
    a, d_ = rng.normal(size=(2, 2)), rng.normal(size=(2, 2)); V1, V2 = a@a.T, d_@d_.T; c1 = rng.uniform(.1, .9); m1, m2 = np.linalg.det(V1) - c1**2, np.linalg.det(V2) - (1-c1)**2
    v1, v2, s, t = rng.uniform(.1, 3, 4); m = s*t*v1*v2 - (s+t)**2/4
    if abs(m) > .05: one.append((adv(np.diag([v1, 0]), np.diag([0, v2]), .5, s, t, 1e-3) > -1e-12) == (m > 0))
    if min(abs(m1), abs(m2)) < .03: continue
    rays = [(1, 0), (0, 1)] + [tuple(rng.uniform(0, 2, 2)) for _ in range(4)]; h.append((all(adv(V1, V2, c1, s, t, 1e-3) > -1e-12 for s, t in rays) == (m1 > 0 and m2 > 0), m1 > 0 and m2 > 0))
check('independent advances: positive for all of them iff det V(i) >= (c_i beta)^2', all(x[0] for x in h) and 50 < sum(x[1] for x in h) < len(h) - 50, '%d cases, %d allowed' % (len(h), sum(x[1] for x in h)))
check('noise on the advancing clock alone: positive iff s t v1 v2 >= (s+t)^2 beta^2/4', all(one) and len(one) > 300, '%d cases' % len(one))
V = np.diag([2, .5]); o1, o2 = np.diag([2., 0]), np.diag([0, .5]); rr = [(1, 0), (0, 1), (1, 2), (3, 1), (1, 1)]
check('at the least noise: one-sided noise fails for unequal advances, shared noise passes for all', [adv(o1, o2, .5, s, t, .1) > -1e-12 for s, t in rr] == [False]*4 + [True] and all(adv(V/2, V/2, .5, s, t, u) > -1e-12 for s, t in rr for u in (.1, 1, 5)))

# ---------- Section 15.4: in the Newtonian limit the order of advance leaves no trace ----------
H1 = np.kron(np.diag([0., 1.]), np.eye(2)); H2 = np.kron(np.eye(2), np.diag([0., 1.3])); chi = .7; I = np.eye(4)
com = lambda A: np.kron(A, I) - np.kron(I, A.T)
def gen(H, noise): return -1j*com(H - chi/2*H1@H2) - noise/2*com(H)@com(H)
A, Bm = gen(H1, chi), gen(H2, chi); U = lambda G, s: expm(s*G)
check('noisy classical channel: advancing clock 1 or clock 2 first gives the same state', np.abs(U(A, .8)@U(Bm, 1.7) - U(Bm, 1.7)@U(A, .8)).max() < 1e-12)
S = (U(A, 1.)@U(Bm, 1.)).reshape(4, 4, 4, 4)
sch = np.array([[S[i, j, i, j] for j in range(4)] for i in range(4)])
check('that channel does not entangle, and it has the full gravitational phase', low(pt(sch, [2, 2], (0,))) > -1e-12 and abs(abs(np.angle(sch[0, 2]*sch[1, 3].conj())) - chi*1.3) < 1e-9)

r_ = lambda t: np.sqrt(1+np.sin(t/2)**2) - np.sin(t/2)
def product_ok(v, t):
    f = lambda s: v*np.exp(1j*s*t/2); M = np.eye(4, dtype=complex); M[0, 2], M[1, 3], M[0, 1], M[2, 3] = f(1), f(-1), f(1), f(-1); M[0, 3] = M[1, 2] = v*v
    M = np.triu(M) + np.triu(M, 1).conj().T; return low(pt(M, [2, 2], (0,))) > 0
check('independent noise: threshold sqrt(1+sin^2)-sin, stricter than the bound for correlated noise', all(product_ok(r_(t)-1e-6, t) and not product_ok(r_(t)+1e-6, t) and r_(t) < sym(t) for t in (.3, 1., 2.)))

# ---------- numbers ----------
G, hb, c = 6.6743e-11, 1.054571817e-34, 2.99792458e8; yr = 3.156e7
print('INFO sqrt(dT1 dT2) for 1 mm, 1 year: %.2e s; optical clocks at 1e-18: %.1e s' % (np.sqrt(hb*G*yr/(c**4*1e-3)), 1e-18*yr))
th = lambda m, dx, d, t: G*m*m*dx*dx*2*t/(hb*d**3)
print('INFO phase for 1e-14 kg, 100 um superpositions along the line of centres, 1 mm apart, per second (leading order in dx/d): %.3f' % th(1e-14, 1e-4, 1e-3, 1))
for t in (.1, .5, 1, np.pi/2): print('INFO theta %.2f  largest classical visibility %.4f' % (t, 1/(1+np.sin(t/2))))
print(f'classical.py: {ok} passed, {bad} failed'); sys.exit(bad > 0)
