#!/usr/bin/env python3
"""Exact four-dimensional sector: cylindrical gravitational waves with a massless scalar field."""
import sympy as sp, mpmath as mp, itertools, sys
ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + str(info) if info != '' else '')); ok += bool(cond); bad += (not cond)
T, R, Z, th = sp.symbols('T R Z theta', real=True); G, L, hb = sp.symbols('G L hbar', positive=True); kap = 8*sp.pi*G
psi, phi, nu = [sp.Function(s)(T, R) for s in ('psi', 'phi', 'nu')]
x = [T, R, Z, th]; wave = lambda f: f.diff(R, 2) + f.diff(R)/R
def ricci(g):
    gi = g.inv(); r = range(4)
    Gam = [[[sum(gi[a, e]*(sp.diff(g[e, b], x[c]) + sp.diff(g[e, c], x[b]) - sp.diff(g[b, c], x[e])) for e in r)/2 for c in r] for b in r] for a in r]
    return sp.Matrix(4, 4, lambda b, d: sum(sp.diff(Gam[a][b][d], x[a]) - sp.diff(Gam[a][b][a], x[d]) + sum(Gam[a][a][e]*Gam[e][b][d] - Gam[a][d][e]*Gam[e][b][a] for e in r) for a in r))
met = lambda s: sp.diag(-sp.exp(2*(nu - psi)), sp.exp(2*(nu - psi)), sp.exp(2*psi), R**2*sp.exp(-2*psi)).subs(s)
nR = R*(psi.diff(T)**2 + psi.diff(R)**2 + kap/2*(phi.diff(T)**2 + phi.diff(R)**2)); nT = 2*R*(psi.diff(T)*psi.diff(R) + kap/2*phi.diff(T)*phi.diff(R))
on = lambda e: sp.simplify(sp.expand(e.doit().subs({psi.diff(T, 2): wave(psi), phi.diff(T, 2): wave(phi)}).doit()))
def residual(nR, nT):
    Ric = ricci(met({})); r2 = {nu.diff(T, 2): sp.diff(nT, T), nu.diff(R, 2): sp.diff(nR, R), nu.diff(T, R): sp.diff(nT, R)}
    dph = [phi.diff(v) for v in x]
    return sp.Matrix(4, 4, lambda a, b: on((Ric[a, b] - kap*dph[a]*dph[b]).subs(r2).subs({nu.diff(T): nT, nu.diff(R): nR})))
E = residual(nR, nT); check('Einstein equation with scalar matter, all components', E == sp.zeros(4, 4))
E = residual(nR + R*phi.diff(R)**2, nT); check('rejected: a wrong matter weight in the metric function', E != sp.zeros(4, 4))
check('metric function independent of the path of slices', on(sp.diff(nR, T) - sp.diff(nT, R)) == 0)
# normalized fields, G3=G/L
P1, P2 = psi/sp.sqrt(4*sp.pi*G/L), sp.sqrt(L)*phi; eps = sum(f.diff(T)**2 + f.diff(R)**2 for f in (P1, P2))/2; flux = sum(f.diff(T)*f.diff(R) for f in (P1, P2)); G3 = G/L
check('radial derivative is 8 pi G3 R times the energy density', sp.simplify(nR - 8*sp.pi*G3*R*eps) == 0); check('time derivative is 8 pi G3 R times the flux', sp.simplify(nT - 8*sp.pi*G3*R*flux) == 0)
check('boundary amplitudes', sp.simplify(2*sp.pi*G3*(P1**2 + P2**2) - (psi**2/2 + 2*sp.pi*G*phi**2)) == 0)
# information formula for a polynomial density and field, symbolic
r, a0, a1, a2, b0, b1 = sp.symbols('r a0 a1 a2 b0 b1'); e_ = a0 + a1*r + a2*r**2; f_ = b0 + b1*r**2; Rp = sp.symbols('R0', positive=True)
S = (2*sp.pi*sp.integrate((Rp**2 - r**2)/(2*Rp)*e_*2*sp.pi*r, (r, 0, Rp)) + sp.pi/(2*Rp)*sp.integrate(f_**2*2*sp.pi*r, (r, 0, Rp)))/hb
En = sp.integrate(e_*2*sp.pi*r, (r, 0, Rp)); lhs = 4*G3*En + 2*sp.pi*G3*f_.subs(r, Rp)**2; rhs = 2*G3*hb/sp.pi/Rp*sp.diff(Rp*S, Rp)
check('metric function from the radial derivative of the disk entropy', sp.simplify(lhs - rhs) == 0)
check('rejected: the same formula without the boundary amplitude', sp.simplify(4*G3*En - rhs) != 0)
# energy at infinity
g3, h0, w = sp.symbols('g3 h0 w', positive=True); H = lambda y: (1 - sp.exp(-4*g3*y))/(4*g3); h1 = sp.symbols('h1', positive=True)
check('clock rate at infinity: dH/dH0 = exp(-nu_inf)', sp.simplify(sp.diff(H(h0), h0) - sp.exp(-4*g3*h0)) == 0)
check('energies compose with a gravitational deficit', sp.simplify(H(h0 + h1) - (H(h0) + H(h1) - 4*g3*H(h0)*H(h1))) == 0)
check('frequency of one quantum in the presence of energy h0', sp.simplify(H(h0 + w) - H(h0) - sp.exp(-4*g3*h0)*H(w)) == 0)
check('energy bound', sp.limit(H(h0), h0, sp.oo) == 1/(4*g3))
# truncated Fock check of the Heisenberg evolution of one mode under H(H0)
import numpy as np
d = 14; a = np.diag(np.sqrt(np.arange(1, d)), 1); num = np.arange(d); gg, om, t = .07, .9, 1.3; Hn = (1 - np.exp(-4*gg*om*num))/(4*gg)
U = np.diag(np.exp(1j*Hn*t)); lhs = U@a@U.conj().T; rhs = np.diag(np.exp(-1j*t*np.exp(-4*gg*om*num)*(1 - np.exp(-4*gg*om))/(4*gg)))@a
check('mode evolution in the proper time of distant observers', np.abs(lhs - rhs).max() < 1e-12, '%.1e' % np.abs(lhs - rhs).max())
# closed form of the Weber-Wheeler-Bonnor pulse, unit width
mp.mp.dps = 25
def pulse(T, R): z = (1 - 1j*T)**2 + R*R; return 2*mp.re(z**-.5), 2*mp.re(1j*(1 - 1j*T)*z**-1.5), 2*mp.re(-R*z**-1.5)
def closed(T, R): q = (1 + R*R - T*T)**2 + 4*T*T; return (1 - 2*R*R*((1 + R*R - T*T)**2 - 4*T*T)/q**2 + (R*R - T*T - 1)/mp.sqrt(q))/2
w_ = 0
for T_, R_ in ((0, .7), (.4, 1.3), (1.5, .9), (2.2, 3.1)):
    val = mp.quad(lambda r: r*(pulse(T_, r)[1]**2 + pulse(T_, r)[2]**2), mp.linspace(0, R_, 5)); w_ = max(w_, abs(val - closed(T_, R_)))
check('closed form of the metric function of the pulse', w_ < 1e-15, mp.nstr(w_, 3))
# closure over arbitrary internal instants T = tau(R): h = w [ (P^2+F'^2)/2 - tau' P F' ]/(1-tau'^2), P = Pi/w, w = 2 pi R (any weight)
m_ = 256; Rg = 2*np.pi*np.arange(m_)/m_; kk = np.fft.fftfreq(m_, 1/m_); kk[m_//2] = 0; der = lambda f: np.fft.ifft(1j*kk*np.fft.fft(f)).real; wt = 2 + .5*np.sin(Rg); dR = 2*np.pi/m_
rng = np.random.default_rng(2); sm = lambda a: a*sum(rng.normal()*np.cos(j*Rg + rng.uniform(0, 6.28)) for j in (1, 2, 3))/2
def Hs(n, st, swap=1.): F, Pi, tau = st; P = Pi/wt; tp = der(tau); return dR*np.sum(n*wt*sum(.5*(p*p + der(f)**2) - swap*tp*p*der(f) for p, f in zip(P, F))/(1 - tp**2))
def vf(n, st, swap=1.):          # (dF, dPi, dtau) along the advance n
    F, Pi, tau = st; P = Pi/wt; tp = der(tau); g = n/(1 - tp**2)
    return [np.array([g*(p - swap*tp*der(f)) for p, f in zip(P, F)]), np.array([der(g*wt*(der(f) - swap*tp*p)) for p, f in zip(P, F)]), n]
def order(n, m, st, swap=1., h=1e-5):
    a, b = vf(n, st, swap), vf(m, st, swap); D = lambda l, v: [(x - y)/(2*h) for x, y in zip(vf(l, [s + h*t for s, t in zip(st, v)], swap), vf(l, [s - h*t for s, t in zip(st, v)], swap))]
    return max(np.abs(x - y).max() for x, y in zip(D(m, a)[:2], D(n, b)[:2]))
st = [np.array([sm(.5), sm(.4)]), np.array([sm(.6), sm(.5)]), sm(.12)]; n_, m2 = 1 + sm(.3), 1 + sm(.3); assert np.abs(der(st[2])).max() < .9
gr = [sm(.1) for _ in range(4)]; h = 1e-5; pert = lambda e: [st[0] + e*np.array(gr[:2]), st[1] + e*np.array(gr[2:]), st[2]]; num = (Hs(n_, pert(h)) - Hs(n_, pert(-h)))/(2*h); X = vf(n_, st); ana = dR*sum(np.sum(-X[1][i]*gr[i] + X[0][i]*gr[2+i]) for i in range(2))
check('evolution between curved instants is generated by the stated energy', abs(num - ana) < 1e-8, '%.9f %.9f' % (num, ana))
check('any order of the clocks gives the same record on arbitrary instants', order(n_, m2, st) < 1e-5, '%.1e' % order(n_, m2, st)); check('rejected: tilt term with the wrong strength', order(n_, m2, st, .8) > 1e-2, '%.1e' % order(n_, m2, st, .8))
# Theorem 11.1(b): the hyperboloid T = -sqrt(R^2+1) is spacelike but not complete; a superposition of plane waves f(T - x.n), f supported in (1/2, 5/2), is not recorded there
ang = (np.arange(4000) + .5)*np.pi/2000; f_ = lambda s: np.where(abs(s - 1.5) < 1, np.exp(1 - 1/np.maximum(1 - (s - 1.5)**2, 1e-300)), 0.); W_ = lambda T, R: f_(T - R*np.cos(ang)).mean()
rr = np.linspace(0, 40, 81); hyp = lambda R: -np.sqrt(R*R + 1); h = 1e-3
wv = lambda T, R: (W_(T+h, R) - 2*W_(T, R) + W_(T-h, R))/h**2 - (W_(T, R+h) - 2*W_(T, R) + W_(T, R-h))/h**2 - (W_(T, R+h) - W_(T, R-h))/(2*h*R)
near = max(max(abs(W_(hyp(R) + d, R)) for d in (-h, 0, h)) for R in rr); eqn = max(abs(wv(T, R)) for T, R in ((1.2, .7), (3., 2.), (2.1, 1.4)))
check('an incomplete instant has the record of flat space while the axis later carries a wave', near == 0 and eqn < 1e-5 and W_(1.5, 0.) > .99, 'field on the instant %.0e, later %.2f, wave equation %.0e' % (near, W_(1.5, 0.), eqn))
check('control: a complete instant with the same tilt inside R = 5 records the wave', max(abs(W_(max(hyp(R), hyp(5.)), R)) for R in rr) > 1e-3)
print('sector.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
