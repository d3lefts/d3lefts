#!/usr/bin/env python3
"""Order independence of the observers' clocks, tested on random curved three-geometries with matter.

Record: metric q_ij and momentum p^ij, scalar (f,g), vector (B_i,E^i) on the torus, spectral derivatives.
Law:    c = (a1 p_ij p^ij + a2 p^2)/sqrt q + a3 p + sqrt q (a4 R + a5)
            + s1 g^2/(2 sqrt q) + sqrt q (s2 |df|^2/2 + U(f))
            + e1 E^2/(2 sqrt q) + sqrt q (e2 F^2/4 + e3 B^2/2) + e4 (div E)^2/(2 sqrt q)      [+ sqrt q r2 R^2, a law outside the class]
Only numpy is used; the equations of motion are the analytic functional derivatives written out below.
"""
import numpy as np, sys, os
n = int(os.environ.get('GRID', 16))
dV = (2*np.pi/n)**3
k = np.fft.fftfreq(n, 1/n); k[n//2] = 0
KS = [k[:, None, None], k[None, :, None], k[None, None, :]]
def d(f, i): return np.fft.ifftn(1j*KS[i]*np.fft.fftn(f, axes=(-3, -2, -1)), axes=(-3, -2, -1)).real
def grad(f): return np.stack([d(f, i) for i in range(3)])
E = lambda s, *a: np.einsum(s, *a, optimize=True)

def geometry(q):
    m = np.moveaxis(q, (0, 1), (-2, -1)); qi = np.moveaxis(np.linalg.inv(m), (-2, -1), (0, 1)); s = np.sqrt(np.linalg.det(m))
    dq = np.stack([d(q, l) for l in range(3)])                                       # dq[l,i,j]
    low = .5*(E('jik...->ijk...', dq) + E('kij...->ijk...', dq) - dq)                # low[i,j,k], first index lowered
    G = E('il...,ljk...->ijk...', qi, low)
    dG = np.stack([d(G, l) for l in range(3)])
    Ric = E('iijk...->jk...', dG) - E('kiji...->jk...', dG) + E('iil...,ljk...->jk...', G, G) - E('ikl...,lji...->jk...', G, G)
    return qi, s, G, Ric, E('ij...,ij...->...', qi, Ric)

def energy_density(z, c):
    q, p, f, g, B, El = z; a, s_, e = c['a'], c['s'], c['e']; qi, s, G, Ric, R = geometry(q)
    pl = E('ia...,jb...,ab...->ij...', q, q, p); tr = E('ij...,ij...->...', q, p); df = grad(f)
    F = grad(B); F = F - np.swapaxes(F, 0, 1); Fu = E('ia...,jb...,ab...->ij...', qi, qi, F); div = sum(d(El[i], i) for i in range(3))
    h = (a[0]*E('ij...,ij...->...', p, pl) + a[1]*tr**2)/s + a[2]*tr + s*(a[3]*R + a[4] + c.get('r2', 0.)*R**2)
    h = h + s_[0]*g**2/(2*s) + s*(s_[1]/2*E('ij...,i...,j...->...', qi, df, df) + c['u']*(f**2/2 + f**4/4))
    return h + e[0]/(2*s)*E('ij...,i...,j...->...', q, El, El) + s*(e[1]/4*E('ij...,ij...->...', F, Fu) + e[2]/2*E('ij...,i...,j...->...', qi, B, B)) + e[3]/(2*s)*div**2

def flow(N, z, c):
    """Hamiltonian vector field of C(N), as (dq,dp,df,dg,dB,dE)."""
    q, p, f, g, B, El = z; a, s_, e = c['a'], c['s'], c['e']; qi, s, G, Ric, R = geometry(q)
    up2 = lambda t: E('ia...,jb...,ab...->ij...', qi, qi, t)
    pm = E('ia...,aj...->ij...', p, q)                                               # p^i_j
    pl = E('ia...,aj...->ij...', q, pm); tr = E('ii...->...', pm); pp = E('ij...,ij...->...', p, pl)
    dN = grad(N); HN = np.stack([grad(dN[i]) for i in range(3)]) - E('kij...,k...->ij...', G, dN); lap = E('ij...,ij...->...', qi, HN)
    qdot = N*((2*a[0]*pl + 2*a[1]*tr*q)/s + a[2]*q)
    dCq = N*((2*a[0]*E('ia...,ja...->ij...', pm, p) + 2*a[1]*tr*p)/s - .5*qi*(a[0]*pp + a[1]*tr**2)/s + a[2]*p)
    dCq = dCq + a[3]*s*(-N*(up2(Ric) - .5*R*qi) + up2(HN) - qi*lap) + .5*a[4]*N*s*qi
    if c.get('r2'):
        W = 2*c['r2']*N*R; dW = grad(W); HW = np.stack([grad(dW[i]) for i in range(3)]) - E('kij...,k...->ij...', G, dW)
        dCq = dCq + s*(-W*up2(Ric) + .5*N*c['r2']*R**2*qi + up2(HW) - qi*E('ij...,ij...->...', qi, HW))
    df = grad(f); dfu = E('ij...,j...->i...', qi, df); U = c['u']*(f**2/2 + f**4/4)
    dCq = dCq - .25*N*s_[0]*g**2*qi/s + N*s*(-.5*s_[1]*E('i...,j...->ij...', dfu, dfu) + .5*qi*(.5*s_[1]*E('i...,i...->...', df, dfu) + U))
    Fl = grad(B); Fl = Fl - np.swapaxes(Fl, 0, 1); Fu = up2(Fl); Bu = E('ij...,j...->i...', qi, B); div = sum(d(El[i], i) for i in range(3))
    Ed = E('ij...,j...->i...', q, El); E2 = E('i...,i...->...', El, Ed); F2 = E('ij...,ij...->...', Fl, Fu); B2 = E('i...,i...->...', B, Bu)
    dCq = dCq + e[0]*N*(.5*E('i...,j...->ij...', El, El) - .25*qi*E2)/s - .25*N*e[3]*div**2*qi/s
    dCq = dCq + N*s*(-.5*e[1]*E('ia...,ab...,jb...->ij...', Fu, q, Fu) - .5*e[2]*E('i...,j...->ij...', Bu, Bu) + .5*qi*(.25*e[1]*F2 + .5*e[2]*B2))
    dCf = -sum(d(N*s*s_[1]*dfu[i], i) for i in range(3)) + N*s*c['u']*(f + f**3)
    dCB = np.stack([-sum(d(N*s*e[1]*Fu[i, j], i) for i in range(3)) for j in range(3)]) + N*s*e[2]*Bu
    dCE = N*e[0]*Ed/s - grad(N*e[3]*div/s)
    return [qdot, -dCq, N*s_[0]*g/s, -dCf, dCE, -dCB]

def momentum_density(z):
    q, p, f, g, B, El = z; pq = E('jk...,ki...->ji...', p, q)
    grav = E('jk...,ijk...->i...', p, np.stack([d(q, i) for i in range(3)])) - 2*np.stack([sum(d(pq[j, i], j) for j in range(3)) for i in range(3)])
    dB = np.stack([d(B, i) for i in range(3)])
    return grav, g*grad(f), E('j...,ij...->i...', El, dB) - np.stack([sum(d(El[j]*B[i], j) for j in range(3)) for i in range(3)])

def relabel(x, z):
    """Lie derivative of the whole record along a vector field x."""
    q, p, f, g, B, El = z; dx = np.stack([d(x, j) for j in range(3)])                 # dx[j,i] = d_j x^i
    adv = lambda t: sum(x[l]*d(t, l) for l in range(3)); div = sum(dx[i, i] for i in range(3))
    s1 = lambda t: t + np.swapaxes(t, 0, 1)
    return [adv(q) + s1(E('ik...,kj...->ij...', dx, q)), adv(p) + div*p - s1(E('ki...,kj...->ij...', dx, p)), adv(f), adv(g) + div*g,
            adv(B) + E('ij...,j...->i...', dx, B), adv(El) + div*El - E('ji...,j...->i...', dx, El)]

def clock_shift(N, M, q):
    w = np.stack([N*d(M, i) - M*d(N, i) for i in range(3)]); return E('ij...,j...->i...', geometry(q)[0], w)

def commutator(N, M, z, c, h=1e-5):
    """(first N then M) minus (first M then N), coefficient of the product of the two clock advances."""
    a, b = flow(N, z, c), flow(M, z, c)
    D = lambda L, v: [(x - y)/(2*h) for x, y in zip(flow(L, [s + h*t for s, t in zip(z, v)], c), flow(L, [s - h*t for s, t in zip(z, v)], c))]
    return [x - y for x, y in zip(D(M, a), D(N, b))]

def bracket(N, M, z, c):
    a, b = flow(N, z, c), flow(M, z, c); t = 0
    for i in (0, 2, 4): t += np.sum(-a[i+1]*b[i] + b[i+1]*a[i])                       # {C(N),C(M)}
    return t*dV

rng = np.random.default_rng(20261224); XG = np.meshgrid(*[2*np.pi*np.arange(n)/n]*3, indexing='ij')
def smooth(amp, shape=()):
    out = np.zeros(shape + (n,)*3)
    for ix in np.ndindex(*shape):
        out[ix] = amp/2.5*sum(rng.normal()*np.cos(sum(v[i]*XG[i] for i in range(3)) + rng.uniform(0, 2*np.pi)) for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (0, 1, -1), (1, 0, 1)])
    return out
def random_state():
    q = smooth(.03, (3, 3)); q = (q + np.swapaxes(q, 0, 1))/2 + np.diag([1., 1.1, .95])[:, :, None, None, None]
    p = smooth(.3, (3, 3)); p = (p + np.swapaxes(p, 0, 1))/2
    return [q, p, smooth(.3), smooth(.3), smooth(.3, (3,)), smooth(.3, (3,))]
def law(kappa=.7, Lam=.28, e2=1.7, mu2=.6, u=.8, **over):
    c = dict(a=[2*kappa, -kappa, 0., -1/(2*kappa), Lam/kappa], s=[1., 1.], u=u, e=[e2, 1/e2, mu2, 1/mu2]); c.update(over); return c
size = lambda t: float(np.abs(t).max())

ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + info if info else '')); ok += bool(cond); bad += (not cond)

if __name__ == '__main__':
    z = random_state(); N, M = 1 + smooth(.3), 1 + smooth(.4); q, p, f, g, B, El = z; qi, s, G, Ric, R = geometry(q); xi = clock_shift(N, M, q)
    up = lambda v: E('ij...,j...->i...', qi, v)
    # 1. analytic equations of motion against finite differences of the energy functional
    c = law(a=list(rng.normal(size=5)), s=list(rng.normal(size=2)), e=list(rng.normal(size=4)), r2=.3); v = random_state(); v[0] = v[0] - np.diag([1., 1.1, .95])[:, :, None, None, None]
    Cn = lambda y: np.sum(N*energy_density(y, c))*dV; h = 1e-5; num = (Cn([a + h*b for a, b in zip(z, v)]) - Cn([a - h*b for a, b in zip(z, v)]))/(2*h)
    X = flow(N, z, c); ana = sum(np.sum(-X[i+1]*v[i] + X[i]*v[i+1]) for i in (0, 2, 4))*dV
    check('equations of motion are the functional derivatives of the energy', abs(num - ana) < 1e-7*abs(ana), '%.10f %.10f' % (num, ana))
    # 2. bracket formula with arbitrary constants
    grav, scal, vect = momentum_density(z); tr = E('ij...,ij...->...', q, p); divx = sum(d(s*xi[i], i) for i in range(3))/s
    F = grad(B); F = F - np.swapaxes(F, 0, 1); div = sum(d(El[i], i) for i in range(3)); worst = 0
    for t in range(6):
        c = law(a=list(rng.normal(size=5)), s=list(rng.normal(size=2)), e=list(rng.normal(size=4))); a, s_, e = c['a'], c['s'], c['e']
        rhs = dV*np.sum(-a[0]*a[3]*E('i...,i...->...', xi, grav) + 2*a[3]*(a[0] + 2*a[1])*tr*divx + s_[0]*s_[1]*E('i...,i...->...', xi, scal)
                        + e[0]*e[1]*E('i...,j...,ij...->...', xi, El, F) - e[2]*e[3]*E('i...,i...->...', xi, B)*div)
        worst = max(worst, abs(bracket(N, M, z, c) - rhs)/(1 + abs(rhs)))
    check('bracket formula for twelve arbitrary constants', worst < 1e-10, 'worst relative error %.1e' % worst)
    # 3. the configuration record selects the constants
    Lx = relabel(xi, z)
    for t in range(3):
        c = law(a=list(rng.normal(size=5)), s=list(rng.normal(size=2)), e=list(rng.normal(size=4))); a, s_, e = c['a'], c['s'], c['e']; mis = commutator(N, M, z, c)
        gradxB = grad(E('i...,i...->...', xi, B)); xF = E('j...,ji...->i...', xi, F)
        r = [mis[0] - (a[0]*a[3]*Lx[0] - 2*a[3]*(a[0] + 2*a[1])*q*divx), mis[2] + s_[0]*s_[1]*Lx[2], mis[4] + e[0]*e[1]*xF + e[2]*e[3]*gradxB]
        check('configuration record, arbitrary constants %d' % t, max(map(size, r)) < 1e-6, 'max residual %.1e' % max(map(size, r)))
    # 4. selected law: every entry agrees up to relabelling, except the geometric momentum, whose defect is x^(i d^j)
    c = law(); mis = commutator(N, M, z, c); dd = up(grav + scal + vect); defect = .5*(E('i...,j...->ij...', xi, dd) + E('j...,i...->ij...', xi, dd))
    names = ['metric', 'geometric momentum', 'scalar', 'scalar momentum', 'vector', 'vector momentum']
    for i, nm in enumerate(names):
        r = mis[i] + Lx[i] + (defect if i == 1 else 0)
        check('order defect of ' + nm, size(r) < 1e-6, 'commutator %.3f, residual %.1e' % (size(mis[i]), size(r)))
    check('without the constraint term the geometric momentum disagrees', size(mis[1] + Lx[1]) > .05, 'size %.3f' % size(mis[1] + Lx[1]))
    # 5. rejected laws
    base = law(); wrong = {'kinetic coefficient -1/3 in place of -1/2': dict(a=[1.4, -1.4/3, 0, -1/1.4, .4]), 'curvature sign reversed (no light cone)': dict(a=[1.4, -.7, 0, 1/1.4, .4]),
        'no spatial curvature term': dict(a=[1.4, -.7, 0, 0, .4]), 'scalar with its own light cone': dict(s=[1., 1.2]), 'vector with its own light cone': dict(e=[1.7, 1.1/1.7, .6, 1/.6]),
        'massive vector without its Gauss term': dict(e=[1.7, 1/1.7, .6, 0.]), 'curvature-squared term with the same record': dict(r2=.05)}
    for nm, ov in wrong.items():
        m_ = commutator(N, M, z, law(**ov)); worst = max(size(m_[i] + Lx[i]) for i in (0, 2, 4)); check('rejected: ' + nm, worst > 1e-2, 'configuration records differ by %.3f' % worst)
    m_ = commutator(N, M, z, law(a=[1.4, -.7, .37, -1/1.4, .4])); check('a trace term a3 is allowed (canonical change of variables)', max(size(m_[i] + Lx[i]) for i in (0, 2, 4)) < 1e-6)
    # 6. fixed background: matter agrees with no constraint
    def fixed(L, y): X = flow(L, y, c); X[0] = X[0]*0; X[1] = X[1]*0; return X
    a_, b_ = fixed(N, z), fixed(M, z); h = 1e-5
    Df = lambda L, v: [(x - y)/(2*h) for x, y in zip(fixed(L, [s0 + h*t for s0, t in zip(z, v)]), fixed(L, [s0 - h*t for s0, t in zip(z, v)]))]
    m_ = [x - y for x, y in zip(Df(M, a_), Df(N, b_))]; r = max(size(m_[i] + Lx[i]) for i in (2, 3, 4, 5)); check('fixed background: matter record agrees although the momentum density is %.2f' % size(scal + vect), r < 1e-6, 'residual %.1e' % r)
    # 7. no law without a constraint: relabelling by the shift x[q] does not preserve the canonical pairing
    dq1 = smooth(.2, (3, 3)); dq1 = (dq1 + np.swapaxes(dq1, 0, 1))/2; dp2 = smooth(.3, (3, 3)); dp2 = (dp2 + np.swapaxes(dp2, 0, 1))/2
    h = 1e-5; dx = (clock_shift(N, M, q + h*dq1) - clock_shift(N, M, q - h*dq1))/(2*h)
    mom = lambda t: sum(momentum_density([q, p + t*dp2, f, g, B, El]))
    lhs = dV*np.sum(dx*(mom(h) - mom(-h))/(2*h)); rhs = dV*np.sum(dp2*relabel(dx, z)[0])
    check('two-form obstruction equals the relabelling of the metric', abs(lhs - rhs) < 1e-8*abs(rhs) and abs(rhs) > 1e-3, '%.8f %.8f' % (lhs, rhs))
    # 8. finite clock steps: third order in the step for admissible data, second order otherwise
    def advance(L, y, t, c, m=4):
        for _ in range(m):
            a_ = t/m; k1 = flow(L, y, c); k2 = flow(L, [u + a_/2*v for u, v in zip(y, k1)], c); k3 = flow(L, [u + a_/2*v for u, v in zip(y, k2)], c); k4 = flow(L, [u + a_*v for u, v in zip(y, k3)], c)
            y = [u + a_/6*(v1 + 2*v2 + 2*v3 + v4) for u, v1, v2, v3, v4 in zip(y, k1, k2, k3, k4)]
        return y
    def invariants(y):
        q, p = y[:2]; s = geometry(q)[1]; pl = E('ia...,jb...,ab...->ij...', q, q, p); return np.array([dV*s.sum(), dV*np.sum(E('ij...,ij...->...', p, pl)/s)])
    one = np.ones((n,)*3); vac = law(Lam=0., u=0.); P = np.array([2/3, 2/3, -1/3])                 # Kasner exponents: sum P = sum P^2 = 1
    K = -P; pk = (K - K.sum())/(2*.7)                                                              # p = (K^ij - K q^ij)/(2 kappa)
    good = [np.eye(3)[:, :, None, None, None]*one, np.diag(pk)[:, :, None, None, None]*one, 0*one, 0*one, np.zeros((3, n, n, n)), np.zeros((3, n, n, n))]
    poor = [t.copy() for t in good]; w = smooth(.15, (3, 3)); poor[1] = poor[1] + (w + np.swapaxes(w, 0, 1))/2
    for nm, y, lo, hi in (('admissible data (Kasner)', good, 2.8, 3.3), ('momentum constraint violated', poor, 1.8, 2.2)):
        gap = [np.abs(invariants(advance(M, advance(N, y, t, vac), t, vac)) - invariants(advance(N, advance(M, y, t, vac), t, vac)))[1] for t in (.08, .04, .02)]
        sl = [np.log2(gap[i]/gap[i+1]) for i in range(2)]; check('finite steps, ' + nm, lo < sl[1] < hi, 'disagreement %.1e %.1e %.1e, order %.2f %.2f' % (*gap, *sl))
    print('orders.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
