#!/usr/bin/env python3
"""Closure in internal time: gravitating clocks (dust) attached to every observer.

h = -sqrt(c^2 - q^ij d_i d_j), c and d_i the energy and momentum densities of geometry, scalar and vector.
Claim: {h(x),h(y)} = 0, so advancing the clock readings in any order gives the same relational record, with no
relabelling and no constraint left on geometry and matter; the constraint says how much the clocks weigh.
"""
import numpy as np, sys
import orders as o
from orders import E, geometry, energy_density, momentum_density, flow, relabel, smooth, size, law, grad, d, dV, n
ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + info if info else '')); ok += bool(cond); bad += (not cond)
def parts(z, c):
    qi = geometry(z[0])[0]; e = energy_density(z, c); m = sum(momentum_density(z)); mu = E('ij...,j...->i...', qi, m); return e, m, mu, e**2 - E('i...,i...->...', m, mu)
def hdens(z, c): e, m, mu, G = parts(z, c); return -np.sqrt(G)
def hflow(N, z, c):
    """Hamiltonian vector field of the integral of N h."""
    e, m, mu, G = parts(z, c); r = np.sqrt(G); lapse, shift = -N*e/r, N*mu/r
    X = [a + b for a, b in zip(flow(lapse, z, c), relabel(shift, z))]
    # explicit dependence of q^ij d_i d_j on the metric: d h/d q_ij at fixed d is  -(1/2h)... = -N mu^i mu^j/(2 r)
    X[1] = X[1] + N*E('i...,j...->ij...', mu, mu)/(2*r); return X
def scalar_parts(z, c):
    """A massless scalar field as the clock: P^4 + 2 sqrt(q) e P^2 + q |d|^2 = 0, h = -P."""
    e, m, mu, G = parts(z, c); s = geometry(z[0])[1]; r = np.sqrt(G); Z = -e + r; return e, mu, r, s, Z
def hdens_s(z, c): e, mu, r, s, Z = scalar_parts(z, c); return -np.sqrt(s*Z)
def hflow_s(N, z, c):
    e, mu, r, s, Z = scalar_parts(z, c); f = -.5*np.sqrt(s/Z); qi = geometry(z[0])[0]
    X = [a + b for a, b in zip(flow(N*f*(e/r - 1), z, c), relabel(-N*f*mu/r, z))]
    X[1] = X[1] - N*(f*E('i...,j...->ij...', mu, mu)/(2*r) - .25*np.sqrt(s*Z)*qi); return X
def comm(N, M, z, c, h=1e-5, hflow=hflow):
    a, b = hflow(N, z, c), hflow(M, z, c); D = lambda L, v: [(x - y)/(2*h) for x, y in zip(hflow(L, [s + h*t for s, t in zip(z, v)], c), hflow(L, [s - h*t for s, t in zip(z, v)], c))]
    return [x - y for x, y in zip(D(M, a), D(N, b))]
if __name__ == '__main__':
    c = law(); z = o.random_state(); z[1] = .25*z[1] + 1.1*np.eye(3)[:, :, None, None, None]; z[4] = .3*z[4]; z[5] = .3*z[5]; z[2] = .3*z[2]; z[3] = .3*z[3]
    e, m, mu, G = parts(z, c); print('   energy density between %.3f and %.3f, smallest c^2-|d|^2 = %.3f, largest |d| = %.3f' % (e.min(), e.max(), G.min(), size(m)))
    check('data describe timelike clocks with positive weight', G.min() > 0 and e.max() < 0)
    N, M = 1 + smooth(.3), 1 + smooth(.4); v = o.random_state(); v[0] = v[0] - np.diag([1., 1.1, .95])[:, :, None, None, None]; h = 1e-5
    H = lambda y: np.sum(N*hdens(y, c))*dV; num = (H([a + h*b for a, b in zip(z, v)]) - H([a - h*b for a, b in zip(z, v)]))/(2*h); X = hflow(N, z, c)
    ana = sum(np.sum(-X[i+1]*v[i] + X[i]*v[i+1]) for i in (0, 2, 4))*dV; check('equations of motion in clock time are the functional derivatives', abs(num - ana) < 1e-6*abs(ana), '%.8f %.8f' % (num, ana))
    a, b = hflow(N, z, c), hflow(M, z, c); br = sum(np.sum(-a[i+1]*b[i] + b[i+1]*a[i]) for i in (0, 2, 4))*dV; scale = sum(np.sum(np.abs(a[i+1]*b[i])) for i in (0, 2, 4))*dV
    check('clock energies commute', abs(br) < 1e-6*scale, 'bracket %.1e, size of the terms %.1f' % (br, scale))
    r = [size(t) for t in comm(N, M, z, c)]; check('order of clock advances is invisible in every entry of the record', max(r) < 2e-4, 'largest disagreement %.1e' % max(r))
    # proper time: lapse^2 - |shift|^2 = N^2
    rr = np.sqrt(G); check('the dust clocks advance by the stated proper time', size((-N*e/rr)**2 - E('i...,i...->...', N*m/rr, N*mu/rr) - N**2) < 1e-12)
    # general constants: the bracket of clock energies equals the integral of (e/w)^2 (N dM - M dN)^i Delta_i
    q, p, f, g, B, El = z; qi, s, Ga, Ric, R = geometry(q); xi = o.clock_shift(N, M, q); grav, scal, vect = momentum_density(z); tr = E('ij...,ij...->...', q, p)
    F = grad(B); F = F - np.swapaxes(F, 0, 1); div = sum(d(El[i], i) for i in range(3)); PF = E('k...,ik...->i...', El, F); rng = np.random.default_rng(3); worst = 0; big = 0
    for _ in range(4):
        t = lambda x: float(x*(1 + .12*rng.normal())); cc = law(a=[t(1.4), t(-.7), t(.05), t(-1/1.4), t(.4)], s=[t(1.), t(1.)], e=[t(1.7), t(1/1.7), t(.6), t(1/.6)]); a_, s_, e_ = cc['a'], cc['s'], cc['e']
        Dl = -(1 + a_[0]*a_[3])*grav + (s_[0]*s_[1] - 1)*scal + (e_[0]*e_[1] - 1)*PF - (e_[2]*e_[3] - 1)*B*div - 2*a_[3]*(a_[0] + 2*a_[1])*s*grad(tr/s)
        en, mm, mu_, GG = parts(z, cc); rhs = dV*np.sum(en**2/GG*E('i...,i...->...', xi, Dl)); a, b = hflow(N, z, cc), hflow(M, z, cc)
        lhs = sum(np.sum(-a[i+1]*b[i] + b[i+1]*a[i]) for i in (0, 2, 4))*dV; worst = max(worst, abs(lhs - rhs)); big = max(big, abs(rhs))
    check('bracket of clock energies for arbitrary constants', worst < 1e-8 and big > 1e-2, 'largest value %.3f, largest deviation %.1e' % (big, worst))
    # another kind of clock: a massless scalar field; the bracket is the integral of (dh/de)^2 (N dM - M dN)^i Delta_i
    Hs = lambda y: np.sum(N*hdens_s(y, c))*dV; num = (Hs([a + 1e-5*b for a, b in zip(z, v)]) - Hs([a - 1e-5*b for a, b in zip(z, v)]))/2e-5; X = hflow_s(N, z, c)
    ana = sum(np.sum(-X[i+1]*v[i] + X[i]*v[i+1]) for i in (0, 2, 4))*dV; check('scalar clock: equations of motion', abs(num - ana) < 1e-6*abs(ana), '%.8f %.8f' % (num, ana))
    r = [size(t) for t in comm(N, M, z, c, hflow=hflow_s)]; check('scalar clock: order of advances is invisible in every entry', max(r) < 2e-4, 'largest disagreement %.1e' % max(r)); worst = big = 0
    for _ in range(3):
        cc = law(a=[t(1.4), t(-.7), t(.05), t(-1/1.4), t(.4)], s=[t(1.), t(1.)], e=[t(1.7), t(1/1.7), t(.6), t(1/.6)]); a_, s_, e_ = cc['a'], cc['s'], cc['e']
        Dl = -(1 + a_[0]*a_[3])*grav + (s_[0]*s_[1] - 1)*scal + (e_[0]*e_[1] - 1)*PF - (e_[2]*e_[3] - 1)*B*div - 2*a_[3]*(a_[0] + 2*a_[1])*s*grad(tr/s)
        en, mu_, r_, s__, Z_ = scalar_parts(z, cc); rhs = dV*np.sum((.5*np.sqrt(s__/Z_)*(en/r_ - 1))**2*E('i...,i...->...', xi, Dl)); a, b = hflow_s(N, z, cc), hflow_s(M, z, cc)
        lhs = sum(np.sum(-a[i+1]*b[i] + b[i+1]*a[i]) for i in (0, 2, 4))*dV; worst = max(worst, abs(lhs - rhs)); big = max(big, abs(rhs))
    check('scalar clock: bracket for arbitrary constants', worst < 1e-8 and big > 1e-3, 'largest value %.3f, largest deviation %.1e' % (big, worst))
    # clocks with their own limiting speed: h = -sqrt(e^2 - c2 |d|^2); closure needs that speed for every field
    def hflow_c(c2):
        def fl(L, y, cc):
            en, mm, mu_, _ = parts(y, cc); r = np.sqrt(en**2 - c2*E('i...,i...->...', mm, mu_)); X = [a + b for a, b in zip(flow(-L*en/r, y, cc), relabel(L*c2*mu_/r, y))]
            X[1] = X[1] + L*c2*E('i...,j...->ij...', mu_, mu_)/(2*r); return X
        return fl
    c2 = 1.3; same = law(a=[1.4, -.7, 0, -c2/1.4, .4], s=[1., c2], e=[1.7, c2/1.7, .6, c2/.6]); r1 = max(size(t) for t in comm(N, M, z, same, hflow=hflow_c(c2))); r2 = max(size(t) for t in comm(N, M, z, same)); r3 = max(size(t) for t in comm(N, M, z, c, hflow=hflow_c(c2)))
    check('clocks share the light cone of all fields: common speed closes, different speeds do not', r1 < 2e-4 and min(r2, r3) > 1e-2, 'disagreement %.1e, %.1e, %.1e' % (r1, r2, r3))
    a_, s_, e_ = law(a=[1.5, -.72, .05, -.68, .41], s=[1.1, .93], e=[1.6, .66, .62, 1.55])['a'], [1.1, .93], [1.6, .66, .62, 1.55]; cc = law(a=a_, s=s_, e=e_); g_ = hflow_c(c2)
    Dl = -(1 + a_[0]*a_[3])*grav + (s_[0]*s_[1] - 1)*scal + (e_[0]*e_[1] - 1)*PF - (e_[2]*e_[3] - 1)*B*div - 2*a_[3]*(a_[0] + 2*a_[1])*s*grad(tr/s); en, mm, mu_, _ = parts(z, cc); y_ = E('i...,i...->...', mm, mu_); r_ = np.sqrt(en**2 - c2*y_)
    He, Hy, H_ = -en/r_, c2/(2*r_), -r_; Xf = He**2 + 2*Hy*(H_ - 2*y_*Hy); rhs = dV*np.sum(E('i...,i...->...', xi, He**2*Dl + Xf*mm)); a, b = g_(N, z, cc), g_(M, z, cc); lhs = sum(np.sum(-a[i+1]*b[i] + b[i+1]*a[i]) for i in (0, 2, 4))*dV
    check('general bracket for clocks of another kind', abs(lhs - rhs) < 1e-8 and abs(rhs) > 1e-2, '%.8f %.8f' % (lhs, rhs))
    # each clock keeps its weight
    X = hflow(N, z, c); h = 1e-5; dw = (hdens([a + h*b for a, b in zip(z, X)], c) - hdens([a - h*b for a, b in zip(z, X)], c))/(2*h); check('the weight of every clock is conserved', size(dw) < 1e-4, 'rate %.1e against %.1f' % (size(dw), size(hdens(z, c))))
    # homogeneous universe: 3 H^2 = kappa (rho_matter + w/a^3) + Lambda
    one = np.ones((n,)*3); a_s, P, fr, gr_ = 1.3, 1.9, .4, .5; I3 = np.eye(3)[:, :, None, None, None]*one; y = [a_s**2*I3, P*I3, fr*one, gr_*one, np.zeros((3, n, n, n)), np.zeros((3, n, n, n))]
    kap, Lam, u_ = .7, .28, .8; qd = hflow(one, y, c)[0][0, 0].mean(); Hub = qd/(2*a_s**2); w = -hdens(y, c).mean(); rho = gr_**2/(2*a_s**6) + u_*(fr**2/2 + fr**4/4)
    check("homogeneous universe: Friedmann's equation with the weight of the clocks as dust", abs(3*Hub**2 - kap*(rho + w/a_s**3) - Lam) < 1e-10, '%.8f %.8f' % (3*Hub**2, kap*(rho + w/a_s**3) + Lam))
    # rejected: same construction with a law that violates agreement
    for nm, ov in {'kinetic coefficient -1/3': dict(a=[1.4, -1.4/3, 0, -1/1.4, .4]), 'vector with its own light cone': dict(e=[1.7, 1.3/1.7, .6, 1/.6]), 'mass without the Gauss term': dict(e=[1.7, 1/1.7, .6, 0.]), 'curvature-squared term': dict(r2=.05)}.items():
        cc = law(**ov)
        if parts(z, cc)[3].min() <= 0: print('   skipped', nm); continue
        r = [size(t) for t in comm(N, M, z, cc)]; check('rejected: ' + nm, max(r) > 2e-3, 'largest disagreement %.1e' % max(r))
    print('clocks.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
