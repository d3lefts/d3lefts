"""Checks for Section 14 (a quantum metric closes, for clocks with weight as well) and for steps of Theorems 11.1, 13.4 and 13.5."""
import sys, itertools
import numpy as np, sympy as sp
rng = np.random.default_rng(6); ok = bad = 0
def check(name, c, note=''):
    global ok, bad
    ok += bool(c); bad += not c; print(('PASS ' if c else 'FAIL ') + name + (' [' + note + ']' if note else ''))
H_ = lambda d: (lambda a: (a + a.conj().T)/2)(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))

# ---------- Lemma 13.3: exchange of left and right multiplication ----------
d = 4; I = np.eye(d)
L = lambda a: np.kron(a, I); R = lambda b: np.kron(I, b.T); ad = lambda a: L(a) - R(a)     # row-major vec: a x b -> (a kron b^T) vec x
def flip(S):
    T = S.reshape(d, d, d, d); out = np.zeros_like(T)                                     # b_ik a_lj = T[l, k, j, i]
    for i, j, k, l in itertools.product(range(d), repeat=4): out[i, j, k, l] = T[l, k, j, i]
    return out.reshape(d*d, d*d)
a, b = H_(d) + 1j*H_(d), H_(d) + 1j*H_(d)
check('the exchange turns a x b into b x a', np.allclose(flip(L(a)@R(b)), L(b)@R(a)))
Hn, Hm = H_(d), H_(d); l1, l2, k1, k2 = (H_(d) for _ in range(4))
Nn = -.5*(ad(l1)@ad(l1) + ad(l2)@ad(l2)); Nm = -.5*(ad(k1)@ad(k1) + ad(k2)@ad(k2)); c_ = lambda x, y: x@y - y@x
cross = c_(1j*ad(Hn), Nm) + c_(Nn, 1j*ad(Hm)); NN = c_(Nn, Nm); HH = c_(1j*ad(Hn), 1j*ad(Hm))
check('Hamiltonian-noise part of the defect is even, noise-noise and Hamiltonian parts are odd', np.allclose(flip(cross), cross) and np.allclose(flip(NN), -NN) and np.allclose(flip(HH), -HH) and min(np.abs(x).max() for x in (cross, NN, HH)) > .1)
# on a reducible algebra the lemma fails: x diagonal, a x b = 0 for all x does not give b x a = 0
e = lambda i, j: np.eye(2)[:, [i]]@np.eye(2)[[j], :]
A, B = e(0, 0), e(1, 0)
xs = [np.diag(v) for v in ([1, 0], [0, 1])]
check('control: without irreducibility the exchange can fail', all(np.allclose(A@x@B, 0) for x in xs) and any(not np.allclose(B@x@A, 0) for x in xs))

# ---------- Section 13.2: transitions between orthogonal states contain only the part of the defect in which a Hamiltonian meets noise ----------
def orth(n):
    q_, _ = np.linalg.qr(rng.normal(size=(d, n)) + 1j*rng.normal(size=(d, n))); return q_.T
act = lambda S, x: (S@x.reshape(-1)).reshape(d, d); ket = lambda u, v: np.outer(u, v.conj()); el = lambda S, u, x, v: u.conj()@act(S, x)@v
xi, Ps = orth(2); et, Pp = orth(2); tot = cross + NN + HH + 1j*ad(H_(d)); two = lambda S: el(S, Ps, ket(xi, et), Pp) + el(S, et, ket(Pp, Ps), xi)
de = lambda H, l: 1j*(H@l - l@H); mixed = lambda: sum(sg*((Ps.conj()@de(H, l)@xi)*(et.conj()@l@Pp) + (Ps.conj()@l@xi)*(et.conj()@de(H, l)@Pp)) for H, ls, sg in ((Hn, (k1, k2), 1), (Hm, (l1, l2), -1)) for l in ls)
check('the sum of a transition and its reverse is twice the mixed part, for any noise, any Hamiltonians and any further derivation', abs(two(tot) - 2*el(cross, Ps, ket(xi, et), Pp)) < 1e-9 and abs(two(NN + HH)) < 1e-9 and abs(el(NN, Ps, ket(xi, et), Pp)) > .1 and abs(el(cross, Ps, ket(xi, et), Pp)) > .1)
check('it needs no product of operators at one side: only the terms l A dl and dl A l enter', abs(el(cross, Ps, ket(xi, et), Pp) - mixed()) < 1e-9)

# ---------- Theorem 13.4(b): noise at points. In a basis of eigenvectors of the tilt, (weight_a + weight_b) sum_k l_k^a l_k^b = 0 ----------
u, v, w, s = sp.symbols('u v w s')      # weights +1, -1, 0 under a tilt
mon = [m for m in sp.itermonomials([u, v, w], 3) if m != 1]; wt = np.array([int(sp.degree(m, u) - sp.degree(m, v)) for m in mon])
tilt = lambda l: sp.expand(u*sp.diff(l, u) - v*sp.diff(l, v)); vec = lambda l: np.array([float(sp.Poly(l, u, v, w).coeff_monomial(m)) for m in mon]); good = []
for _ in range(25):
    c_l = rng.integers(-2, 3, (3, len(mon))); ls = [sum(int(c)*m for c, m in zip(row, mon)) for row in c_l]; G_ = sum(np.outer(vec(tilt(l)), vec(l)) + np.outer(vec(l), vec(tilt(l))) for l in ls); D_ = np.diag(G_)
    good.append(np.allclose(G_, (wt[:, None] + wt)*(c_l.T@c_l)) and all((D_[a] != 0) == (wt[a] != 0 and (c_l[:, a] != 0).any()) for a in range(len(mon))))
check('the diagonal of this equation detects every component of nonzero weight', all(good), '%d random triples of cubic polynomials' % len(good))
ls = [u*v, w**2, w*u*v]; check('scalars pass: u v, w^2 and w u v', all(tilt(l) == 0 for l in ls))

# ---------- Theorem 11.1(e): Einstein tensor of the sector is polynomial once common factors are removed ----------
T, Rr, Z, th = X = sp.symbols('T R Z theta', positive=True); nu, psi, ph = (sp.Function(n)(T, Rr) for n in ('nu', 'psi', 'phi')); kap = sp.symbols('kappa')
g = sp.diag(-sp.exp(2*(nu - psi)), sp.exp(2*(nu - psi)), sp.exp(2*psi), Rr**2*sp.exp(-2*psi)); gi = g.inv()
G = [[[sum(gi[i, l]*(sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l])) for l in range(4))/2 for k in range(4)] for j in range(4)] for i in range(4)]
Ric = lambda j, k: sum(sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k]) + sum(G[i][i][l]*G[l][j][k] - G[i][k][l]*G[l][j][i] for l in range(4)) for i in range(4))
wave = lambda f: -sp.diff(f, T, 2) + sp.diff(f, Rr, 2) + sp.diff(f, Rr)/Rr
Rtt, Rrr, Rtr, Rzz, Rthth = (sp.simplify(sp.expand(Ric(*p))) for p in ((0, 0), (1, 1), (0, 1), (2, 2), (3, 3)))
f1 = sp.simplify(Rzz*sp.exp(2*nu - 4*psi)); f2 = sp.simplify(Rthth*sp.exp(2*nu)/Rr**2)
check('R_ZZ and R_thth are a common factor times the wave equation', sp.simplify(f1 + wave(psi)) == 0 and sp.simplify(f2 - wave(psi)) == 0)
noexp = all(not sp.expand(x).has(sp.exp) for x in (Rtt, Rrr, Rtr)); lin = all(sp.expand(sp.diff(x.subs(nu, s*nu).doit(), s, 2)) == 0 for x in (Rtt, Rrr, Rtr))
check('R_TT, R_RR, R_TR contain no exponential, are linear in nu and quadratic in psi', noexp and lin)
nT, nR = Rr*(2*sp.diff(psi, T)*sp.diff(psi, Rr) + kap*sp.diff(ph, T)*sp.diff(ph, Rr)), Rr*(sp.diff(psi, T)**2 + sp.diff(psi, Rr)**2 + kap/2*(sp.diff(ph, T)**2 + sp.diff(ph, Rr)**2))
def put(x): return sp.expand(x.subs({sp.diff(nu, T, 2): sp.diff(nT, T), sp.diff(nu, Rr, 2): sp.diff(nR, Rr), sp.diff(nu, T, Rr): sp.diff(nT, Rr)}).subs({sp.diff(nu, T): nT, sp.diff(nu, Rr): nR}).doit())
res = [put(Rtt - kap*sp.diff(ph, T)**2), put(Rrr - kap*sp.diff(ph, Rr)**2), put(Rtr - kap*sp.diff(ph, T)*sp.diff(ph, Rr))]
onw = [sp.simplify(r.subs({sp.diff(psi, T, 2): sp.diff(psi, Rr, 2) + sp.diff(psi, Rr)/Rr, sp.diff(ph, T, 2): sp.diff(ph, Rr, 2) + sp.diff(ph, Rr)/Rr})) for r in res]
check('with (11.2) and the wave equations these components vanish, every term being linear or quadratic in the fields', all(x == 0 for x in onw))

# ---------- Theorem 14.1: first interacting order ----------
q1, q2, p1, p2, hb = sp.symbols('q1 q2 p1 p2 hbar'); xs = (q1, q2); ps = (p1, p2)
def moyal(f, g_, n=4):
    out = 0
    for k in range(n):
        t = 0
        for idx in itertools.product(range(4), repeat=k):
            ff, gg, sg = f, g_, 1
            for i in idx:
                if i < 2: ff, gg = sp.diff(ff, xs[i]), sp.diff(gg, ps[i])
                else: ff, gg, sg = sp.diff(ff, ps[i-2]), sp.diff(gg, xs[i-2]), -sg
            t += sg*ff*gg
        out += (sp.I*hb/2)**k/sp.factorial(k)*t
    return sp.expand(out)
pb = lambda f, g_: sum(sp.diff(f, x)*sp.diff(g_, p) - sp.diff(f, p)*sp.diff(g_, x) for x, p in zip(xs, ps))
def rp(deg): return sum(int(rng.integers(-3, 4))*m for m in sp.itermonomials(xs + ps, deg) if sp.Poly(m, *xs, *ps).total_degree() == deg)
dev = lambda f, g_: sp.expand(moyal(f, g_) - moyal(g_, f) - sp.I*hb*pb(f, g_))
check('linear x cubic and quadratic x quadratic: commutator = i hbar x bracket, no ordering term', all(dev(rp(a), rp(b)) == 0 for a, b in ((1, 3), (2, 2), (1, 3), (2, 2))))
check('control: cubic x cubic does have an ordering term, so higher orders need Theorem 14.3', any(dev(rp(3), rp(3)) != 0 for _ in range(3)))
# Finite inversion-invariant cutoff on the integer sphere. Compare full counting measures.
from collections import Counter
from itertools import product as triples
def cutoff_signatures(k, skew=False, radius=5):
    grid = {p for p in triples(range(-radius, radius+1), repeat=3)
            if 0 < sum(t*t for t in p) <= radius**2 and (not skew or p[0] >= 0)}
    weights = Counter()
    for q in grid:
        r = tuple(-ki-qi for ki,qi in zip(k,q))
        if r not in grid: continue
        a,b,dot = sum(t*t for t in q),sum(t*t for t in r),sum(x*y for x,y in zip(q,r))
        if a*b == dot*dot and dot < 0: continue
        weights[(a,b,dot)] += 1
    return weights
ks = [(2,-1,1),(3,0,1),(1,2,-3)]
opposite = lambda k: tuple(-v for v in k)
check('finite cutoff: identical invariant multisets for opposite momenta, asymmetric half-ball fails',
      all(cutoff_signatures(k) and cutoff_signatures(k)==cutoff_signatures(opposite(k)) and
          not cutoff_signatures(k,True) and cutoff_signatures(opposite(k),True) for k in ks))

# ---------- Theorem 14.3: a deformation of an exact complex is exact; the slab generates everything ----------
P_ = 1000003
def rank(M):
    M = np.array(M, dtype=object) % P_; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; M[r] = M[r]*pow(int(M[r, c]), -1, P_) % P_
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c]*M[r]) % P_
        r += 1
        if r == rows: break
    return r
def series(D0, order):
    """d = g d0 g^-1 with g = 1 + sum lambda^n g_n, as a block Toeplitz matrix modulo lambda^order"""
    n = len(D0); g_ = [np.eye(n, dtype=object).astype(object)] + [rng.integers(-3, 4, (n, n)).astype(object) for _ in range(order-1)]; inv = [g_[0]]
    for m in range(1, order): inv.append(-sum(g_[i]@inv[m-i] for i in range(1, m+1)))
    ds = [sum(g_[i]@D0@inv[m-i] for i in range(m+1)) for m in range(order)]
    M = np.zeros((n*order, n*order), dtype=object)
    for i in range(order):
        for j in range(i+1): M[i*n:(i+1)*n, j*n:(j+1)*n] = ds[i-j]
    return M
n = 3; D0 = np.zeros((2*n, 2*n), dtype=object); D0[n:, :n] = np.array([[1, 2, 0], [0, 1, 1], [1, 0, 3]], dtype=object); M = series(D0, 4)
check('exact at order zero implies exact at every order', not ((M@M) != 0).any() and 2*rank(M) == len(M))
D1 = D0.copy(); D1[n:, 0] = 0; M = series(D1, 4)
check('control: not exact at order zero, not exact later', not ((M@M) != 0).any() and 2*rank(M) < len(M))
def slab(vel, coup, steps=6, N=8, width=3):
    """coupled lattice wave equations P = second time difference - coupling; columns of P(compact) + slab must span all compact sources"""
    f = 2; idx = lambda t, x, c: ((t*N + x%N)*f + c); size = steps*N*f; cols = []
    for t in range(1, steps-1):
        for x in range(N):
            for c in range(f):
                v_ = np.zeros(size, dtype=object); v_[idx(t+1, x, c)] += 1; v_[idx(t-1, x, c)] += 1; v_[idx(t, x+1, c)] -= 1; v_[idx(t, x-1, c)] -= 1
                for e_ in range(f): v_[idx(t, x, e_)] += int(coup[t, x, min(c, e_), max(c, e_)])
                cols.append(v_)
    for t in range(2, 2+width):
        for x in range(N):
            for c in range(f): v_ = np.zeros(size, dtype=object); v_[idx(t, x, c)] = 1; cols.append(v_)
    return rank(np.array(cols).T), size
cp = rng.integers(-3, 4, (6, 8, 2, 2)); a1, a2 = slab(1, cp, width=2), slab(1, cp, width=1)
check('coupled wave equations: sources in a slab of two steps generate all of them; one step is not enough', a1[0] == a1[1] and a2[0] < a2[1], 'rank %d of %d; %d' % (a1[0], a1[1], a2[0]))

# ---------- Corollary 14.7: quantum clocks with weight. One field psi = sqrt(n) exp(-i m t) z holds the reading t, the labels phi_i, the weight and the motion of the clocks ----------
eta = np.diag([-1., 1, 1, 1]); quad = lambda u, v: np.einsum('m...,mn,n...->...', np.conj(u), eta, v).sum().real
def wave_identity(Nc):
    z = rng.normal(size=Nc) + 1j*rng.normal(size=Nc); z /= np.linalg.norm(z); dz = rng.normal(size=(4, Nc)) + 1j*rng.normal(size=(4, Nc)); dz -= np.outer((dz@z.conj()).real, z)      # |z| = 1 stays
    n_, m_, th, dn, dt = rng.uniform(.3, 2), rng.uniform(1, 4), rng.uniform(0, 6), rng.normal(size=4), rng.normal(size=4); be = (-1j*(dz@z.conj())).real
    dpsi = np.exp(-1j*m_*th)/m_*(np.outer(dn/(2*np.sqrt(n_)), z) + np.sqrt(n_)*(dz - 1j*m_*np.outer(dt, z))); sq = lambda a: a@eta@a
    return abs(-quad(dpsi, dpsi) - (n_*(-sq(dt - be/m_)) - (sq(dn)/(4*n_) + n_*(quad(dz, dz) - sq(be)))/m_**2))
check('the gradient term of the field is the clock term, plus two terms with the factor 1/m^2', max(wave_identity(k) for k in (1, 2, 3, 8, 27) for _ in range(20)) < 1e-10)
def dust(m_, n_, h=1e-6):      # psi = sqrt(n)/m exp(-imt), V = m^2 |psi|^2: energy density |psi_t|^2 + V, pressure |psi_t|^2 - V
    f_ = lambda t: np.sqrt(n_)/m_*np.exp(-1j*m_*t); kin = abs((f_(h/m_) - f_(-h/m_))/(2*h/m_))**2; V_ = m_**2*abs(f_(0))**2; return kin + V_, kin - V_
check('dust at rest has the energy density 2n for every mass m, so that G keeps its value; sqrt(n) exp(-imt) would give 2 m^2 n', all(np.allclose(dust(m_, .7), (1.4, 0)) for m_ in (1., 10., 1000.)))
x_ = sp.symbols('x', real=True); z1 = sp.Matrix([sp.exp(-sp.I*x_)/2, 1/sp.sqrt(2), sp.exp(sp.I*x_)/2]); d1, d2 = z1.diff(x_), z1.diff(x_, 2); ip_ = lambda a, b: sp.simplify((a.H*b)[0]); rs = d2 - z1*ip_(z1, d2) - d1*ip_(d1, d2)/ip_(d1, d1)
check('control: at finite m the field equation leaves the coherent states (spin 1, residual 1/4), so the fluid is a limit only', ip_(z1, d1) == 0 and ip_(rs, rs) == sp.Rational(1, 4))
lb = lambda tj, q: np.sqrt(float(sp.binomial(tj, q)))
spin = lambda tj, th, ph: np.array([lb(tj, q)*np.cos(th/2)**(tj - q)*np.sin(th/2)**q*np.exp(-1j*(tj/2 - q)*ph) for q in range(tj + 1)])
def labels(tj, h=1e-5):
    a0, a1 = rng.uniform(.5, 2.6, 3), rng.normal(size=3); b0, b1 = rng.uniform(0, 6, 3), rng.normal(size=3); Zt = lambda s: np.kron(np.kron(*(spin(tj, a0[k] + s*a1[k], b0[k] + s*b1[k]) for k in (0, 1))), spin(tj, a0[2] + s*a1[2], b0[2] + s*b1[2]))
    z, dz = Zt(0), (Zt(h) - Zt(-h))/(2*h); be = (-1j*np.vdot(z, dz)).real; return abs(be + tj/2*(np.cos(a0)*b1).sum()) + abs(np.vdot(dz, dz).real - be**2 - tj/4*(a1**2 + np.sin(a0)**2*b1**2).sum())
check('three internal spins J: beta = -J sum cos(theta_i) d phi_i, and the last term grows like J only', max(labels(tj) for tj in (1, 2, 3, 6) for _ in range(5)) < 1e-6)
nu_ = sp.symbols('nu', positive=True); rh = sp.Function('rho')(nu_); r1, r2 = rh.diff(nu_), rh.diff(nu_, 2); nn_, vv = nu_/(2*r1), rh - nu_*r1/2; v1 = sp.simplify(vv.diff(nu_)/nn_.diff(nu_)); v2 = sp.simplify(v1.diff(nu_)/nn_.diff(nu_)); cs2 = nu_*r2/r1
check('every equation of state rho(nu) gives one potential v(n) with the same density of clocks, energy density, pressure and sound', all(sp.simplify(x) == 0 for x in (v1 - r1**2, nn_*v1 + vv - rh, nn_*v1 - vv - (nu_*r1 - rh), 4*nn_**2*v1 - nu_**2, nn_*v2/(2*v1 + nn_*v2) - cs2, nn_.diff(nu_) - (1 - cs2)/(2*r1), v2 - 4*r1**3*cs2/(nu_*(1 - cs2)))))
def freq(k, V1, nV2):      # field equation about sqrt(n) exp(-i mu t), mu^2 = V': real and imaginary part, first order in time
    mu = np.sqrt(V1); return np.linalg.eigvals(np.array([[0, 0, 1, 0], [0, 0, 0, 1], [-k*k - 2*nV2, 0, 0, -2*mu], [0, -k*k, 2*mu, 0.]]))/1j
low = lambda k, V1, nV2: min(abs(freq(k, V1, nV2).real)); snd = [abs((low(1e-3, V1, x)/1e-3)**2/(x/(2*V1 + x)) - 1) for V1, x in ((25., 25.), (25., 400.), (4., .3))]
check('its small waves: sound of the equation of state for a convex potential, sqrt(m^2 + k^2) - m instead of zero for dust', max(snd) < 1e-3 and abs(low(1., 25., 0.) - (np.sqrt(26) - 5)) < 1e-9, 'deviation %.0e' % max(snd))
check('control: a concave potential, as sound faster than light would need, has growing waves', min(freq(1., 25., -80.).imag) < -.5 and abs(freq(1., 25., 25.).imag).max() < 1e-9)
def cloud(m, l=.3, Ng=160, t=1.):
    """2J+1 free fields of mass m, J = l m, on a flat torus: clocks that start with reading 0, labels (theta, phi)(x0) and the velocity that beta gives them; compared at time t with clocks that move freely"""
    from scipy.ndimage import map_coordinates; from scipy.special import gammaln
    Lx = 2*np.pi; g_ = np.arange(Ng)*Lx/Ng; x, y = np.meshgrid(g_, g_, indexing='ij'); k = np.fft.fftfreq(Ng, 1/Ng); kx, ky = np.meshgrid(k, k, indexing='ij'); w = np.sqrt(m*m + kx**2 + ky**2); tj = int(round(2*l*m))
    C = .6*np.sin(x) + .25*np.cos(y); th = np.arccos(C); f = y + .4*np.sin(x); den = 1 + .4*np.cos(x - y); amp = lambda q: np.exp(.5*(gammaln(tj+1) - gammaln(q+1) - gammaln(tj-q+1)) + (tj-q)*np.log(np.cos(th/2)) + q*np.log(np.sin(th/2)))
    px, py = -l*C*.4*np.cos(x), -l*C; E = np.sqrt(1 + px**2 + py**2); vx, vy = px/E, py/E; X, Y = ((x + vx*t)*Ng/Lx) % Ng, ((y + vy*t)*Ng/Lx) % Ng; at = lambda F: map_coordinates(F, [X, Y], order=5, mode='grid-wrap')
    D, D0, Jx, Jy = (np.zeros((Ng, Ng)) for _ in range(4)); ov = np.zeros((Ng, Ng), complex)
    for q in range(tj + 1):
        a = np.fft.fft2(np.sqrt(den)*amp(q)*np.exp(-1j*(tj/2 - q)*f)); s = np.fft.ifft2(a); D0 += (np.conj(s)*np.fft.ifft2(a*w)).real/m; a = a*np.exp(-1j*w*t); s = np.fft.ifft2(a)
        D += (np.conj(s)*np.fft.ifft2(a*w)).real/m; Jx += (np.conj(s)*np.fft.ifft2(a*kx)).real/m; Jy += (np.conj(s)*np.fft.ifft2(a*ky)).real/m; ov += amp(q)*np.exp(1j*(tj/2 - q)*f)*(at(s.real) + 1j*at(s.imag))
    d_ = lambda F: [np.fft.ifft2(1j*q_*np.fft.fft2(F)).real for q_ in (kx, ky)]; (a1, a2), (b1, b2) = d_(vx), d_(vy); det = (1 + t*a1)*(1 + t*b2) - t*t*a2*b1; ux, uy = at(Jx)/at(D), at(Jy)/at(D)
    tau = t*np.sqrt(1 - vx**2 - vy**2); return np.array([np.abs(at(D) - D0/det).max(), max(np.abs(ux - vx).max(), np.abs(uy - vy).max()), np.abs(np.angle(ov*np.exp(1j*m*tau))/m).max()]), np.abs(d_(py)[0] - d_(px)[1]).max(), max(np.abs(ux).max(), np.abs(uy).max())
c1, c2 = cloud(30), cloud(60)
check('clocks that swirl: density, velocity and the reading of every labelled clock approach those of free fall and proper time as 1/m', (c2[0] < .02).all() and all(abs(r - 2) < .2 for r in c1[0]/c2[0]) and c2[1] > .2, 'errors %.4f, %.4f, %.4f at m = 60, half of those at m = 30; vorticity %.2f' % (*c2[0], c2[1]))
check('control: without the internal state the clocks would be at rest', c2[2] > .1, 'speed up to %.2f' % c2[2])

# ---------- Corollary 14.7, remaining case: a field of fixed length ----------
Xs, n0, v0 = sp.symbols('X n0 v0', positive=True); nu_ = sp.symbols('nu', positive=True); P_, r_ = n0*Xs - v0, n0*Xs + v0; rn = r_.subs(Xs, (nu_/(2*n0))**2)
check('the field of fixed length: rho + P = nu rho\', readings advance at rho\' = sqrt X, sound at the speed of light', sp.simplify((r_ + P_).subs(Xs, (nu_/(2*n0))**2) - nu_*sp.diff(rn, nu_)) == 0 and sp.simplify(sp.diff(rn, nu_) - nu_/(2*n0)) == 0 and sp.simplify(sp.diff(P_, Xs)/sp.diff(r_, Xs)) == 1)
# ---------- Theorem 14.1: the cutoff can be removed ----------
gq = np.linspace(-9, 9, 73); k_, kp = np.array([.8, .1, -.5]), np.array([-.3, .9, .4]); qq = np.stack(np.meshgrid(gq, gq, gq, indexing='ij'), -1) + k_; d3 = (gq[1] - gq[0])**3; ga = lambda p, a: np.exp(-((p - a)**2).sum(-1)/2); a_, b_ = np.array([.3, -.2, .1]), np.array([-.4, .5, .2]); m2_ = .49
one = lambda x, y, c: ((qq@k_ + m2_)*ga(k_ - qq, x)*ga(qq - kp, y)*c).sum()*d3                       # phi-pi kernel of [E(n),E(m)], one contraction, n-hat and m-hat Gaussian
rhs_ = lambda x, y: (((qq - kp)@k_)*ga(k_ - qq, x)*ga(qq - kp, y)).sum()*d3; target = rhs_(a_, b_) - rhs_(b_, a_)
er = [abs(one(a_, b_, c) - one(b_, a_, c) - target) for c in (np.exp(-(qq**2).sum(-1)/L_**2) for L_ in (8, 16, 32, 64))]
check('the kernel with one contraction converges to the momentum density as the cutoff is removed', er[-1] < 1e-3 and all(3 < x/y < 5 for x, y in zip(er, er[1:])), ' '.join('%.1e' % x for x in er))
check('control: without the exchange of the two advances it does not', abs(one(a_, b_, 1.) - target) > .1)
# ---------- Theorem 14.3: the homotopy, on a chain with P = second difference in time minus coupled second difference in space ----------
Tn, Xn = 22, 5; Vt = np.arange(Tn*Xn).reshape(Tn, Xn)
def Pf(f):                                                                                          # f of finite support in time, periodic in space
    g = np.zeros((Tn, Xn)); F = np.pad(f, ((1, 1), (0, 0))); lap = np.roll(f, 1, 1) + np.roll(f, -1, 1) - 2*f; return F[2:] + F[:-2] - 2*f - .4*lap + .3*f
def solve(f, s):                                                                                    # retarded (s = 1) or advanced (s = -1) inverse
    f = f[::s]; g = np.zeros((Tn + 1, Xn))
    for t in range(Tn): u = g[t]; g[t+1] = f[t] + 2*u - (g[t-1] if t else 0) + .4*(np.roll(u, 1) + np.roll(u, -1) - 2*u) - .3*u
    return g[:Tn][::s]
chi = np.clip((np.arange(Tn) - 9)/3., 0, 1)[:, None]; al = lambda f: (1 - chi)*solve(f, 1) + chi*solve(f, -1); inn = np.zeros((Tn, Xn)); inn[4:18] = 1
bas = np.eye(Tn*Xn).reshape(-1, Tn, Xn); keep = [i for i in range(Tn*Xn) if inn.flat[i]]; mat = lambda op: np.array([op(b).ravel() for b in bas]).T; PM, AM = mat(Pf), mat(al); one_ = np.eye(Tn*Xn); Th = one_ - PM@AM
slabN = [i for i in range(Tn*Xn) if not 8 <= i//Xn <= 13]
check('homotopy for one argument: alpha P = 1, and 1 - P alpha moves a source into the slab', np.abs((AM@PM - one_)[:, keep]).max() < 1e-9 and np.abs(Th[np.ix_(slabN, keep)]).max() < 1e-9)
f2 = np.zeros((Tn*Xn, Tn*Xn)); f2[np.ix_(keep, keep)] = rng.normal(size=(len(keep), len(keep))); moved = Th@f2@Th.T; H1, H2 = AM@f2, Th@f2@AM.T
check('homotopy for two arguments: the kernel changes by P of explicit kernels and ends in the slab', np.abs(f2 - moved - PM@H1 - H2@PM.T).max() < 1e-8*np.abs(moved).max() and np.abs(moved[slabN]).max() < 1e-8*np.abs(moved).max() and np.abs(moved[:, slabN]).max() < 1e-8*np.abs(moved).max())
bad_a = mat(lambda f: solve(f, 1)); check('control: the retarded inverse alone leaves sources that reach the end of time', np.abs((bad_a@one_[:, keep]).reshape(Tn, Xn, -1)[-1]).max() > 1e-2)
# ---------- Corollary 14.4: closed evolution has no noise ----------
from scipy.linalg import expm
h1, h2 = np.diag([0, 1.]), np.diag([0, 1.3]); K1 = np.kron(h1, np.eye(2)); K2 = np.kron(np.eye(2), h2); chi = .7
gen = lambda A, K: 1j*(K@A - A@K); D = lambda G_, A, B: G_(A.conj().T@B) - G_(A.conj().T)@B - A.conj().T@G_(B); d = 4
Kc = K1 - chi/2*K1@K2; A, B = H_(4), H_(4); G1 = lambda A: gen(A, Kc); G2 = lambda A: gen(A, Kc) - .1*(K1@(K1@A - A@K1) - (K1@A - A@K1)@K1)
check('the noise form vanishes for the quantum interaction and not for the classical channel', np.abs(D(G1, A, B)).max() < 1e-12 and np.abs(D(G2, A, B)).max() > 1e-2)
phi = np.exp(1j*chi*1.3*np.array([0, 0, 0, 1.])); st = (phi/2).reshape(2, 2); r1 = st@st.conj().T; pur = np.trace(r1@r1).real
check('unit visibilities with a phase lie outside the classical region, and the state is entangled', 2*abs(np.cos(chi*1.3/2)) + 2*abs(np.sin(chi*1.3/2)) > 2 and pur < .99, 'purity %.3f' % pur)
GN, hh, c0 = 6.6743e-11, 1.054571817e-34, 2.99792458e8; q_ = 41/(10*np.pi)*GN*hh/(c0**3*1e-6)
check('relative quantum correction to Newton\'s law at 1 mm', abs(q_/3.4e-64 - 1) < .02, '%.2e' % q_)
print(f'quantum.py: {ok} passed, {bad} failed'); sys.exit(bad > 0)
