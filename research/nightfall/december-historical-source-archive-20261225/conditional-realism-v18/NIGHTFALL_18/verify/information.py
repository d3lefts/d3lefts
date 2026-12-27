#!/usr/bin/env python3
"""Relative entropies of finite segments of an oscillator chain determine the metric of an exact gravitational wave.

Chain: H = sum p_j^2/2 + sum_j j (x_j/sqrt(j-1/2) - x_{j+1}/sqrt(j+1/2))^2/2, sites at radius j-1/2, links at radius j.
Its potential matrix is 2(1-J) with J the Jacobi matrix of the Legendre polynomials, so the vacuum correlators of the
infinite chain are finite sums of squared 3j symbols (exact rational numbers times square roots).
"""
import mpmath as mp, sys, json
from fractions import Fraction as Fr
from math import factorial as f
mp.mp.dps = 260
ok = bad = 0
def check(name, cond, info=''):
    global ok, bad
    print(('PASS ' if cond else 'FAIL ') + name + (' ' + str(info) if info != '' else '')); ok += bool(cond); bad += (not cond)
def threej2(l, m, k):
    s = l + m + k
    if s % 2 or k < abs(l - m) or k > l + m: return Fr(0)
    g = s//2; return Fr(f(s - 2*l)*f(s - 2*m)*f(s - 2*k), f(s + 1))*Fr(f(g), f(g - l)*f(g - m)*f(g - k))**2
def correlators(n):
    X, P = mp.zeros(n, n), mp.zeros(n, n); num = lambda q: mp.mpf(q.numerator)/q.denominator
    for l in range(n):
        for m in range(l, n):
            t = {k: threej2(l, m, k) for k in range(m - l, l + m + 1, 2)}; w = mp.sqrt((l + mp.mpf(1)/2)*(m + mp.mpf(1)/2))
            X[l, m] = X[m, l] = w*num(sum(t.values())); P[l, m] = P[m, l] = -4*w*num(sum(v/((2*k - 1)*(2*k + 3)) for k, v in t.items()))
    return X, P
def modular(X, P, n):
    Lc = mp.cholesky(X[:n, :n]); S = Lc.T*P[:n, :n]*Lc; ev, U = mp.eigsy((S + S.T)/2); c = [mp.sqrt(e) for e in ev]; h = mp.mpf(1)/2
    return Lc, U, ev, [mp.log((x + h)/(x - h))/(2*x) for x in c], min(c) - h
def entropy(md, x, p):
    """Relative entropy to the vacuum of the first n sites after the displacement (x,p)."""
    Lc, U, ev, g, _ = md; n = len(x); y = U.T*(Lc.T*mp.matrix(p)); z = U.T*mp.lu_solve(Lc, mp.matrix(x))
    return sum(g[i]*(y[i]**2 + ev[i]*z[i]**2) for i in range(n))
def sites(n): return [mp.mpf(2*j + 1)/2 for j in range(n)]
def pulse(T, R): z = (1 - 1j*T)**2 + R*R; return 2*mp.re(z**-mp.mpf('.5')), 2*mp.re(1j*(1 - 1j*T)*z**-mp.mpf('1.5'))
def nu(T, R): q = (1 + R*R - T*T)**2 + 4*T*T; return (1 - 2*R*R*((1 + R*R - T*T)**2 - 4*T*T)/q**2 + (R*R - T*T - 1)/mp.sqrt(q))/2

if __name__ == '__main__':
    A = 16; top = int(3.5*A) + 1; X, P = correlators(top + 1)
    # vacuum of the infinite chain: X P0 relation and direct quadrature of one entry
    J = lambda j: mp.mpf(j)/mp.sqrt(4*mp.mpf(j)**2 - 1); r = 6
    V = mp.zeros(top + 1, top + 1)
    for j in range(top + 1):
        V[j, j] = 2
        if j: V[j, j-1] = V[j-1, j] = -2*J(j)
    W = V*X; check('correlators satisfy P = V X', max(abs(W[i, j] - P[i, j]) for i in range(top) for j in range(top)) < mp.mpf(10)**-200)
    mp.mp.dps = 40; p_ = lambda l, x: mp.sqrt(l + mp.mpf(1)/2)*mp.legendre(l, x)
    q_ = mp.quad(lambda u: p_(3, 1 - u*u)*p_(5, 1 - u*u)*2/mp.sqrt(2), [0, mp.sqrt(2)])/2; check('correlator against direct integration', abs(q_ - X[3, 5]) < 1e-30); mp.mp.dps = 260
    cache = {}
    def md(n):
        if n not in cache: cache[n] = modular(X, P, n)
        return cache[n]
    # disk formula: 2 pi int beta T00 + pi/(2 R0) int phi^2
    prof = {'at rest': (lambda x: mp.cos(2*x)*mp.exp(-x*x), lambda x: mp.mpf(0)), 'moving': (lambda x: mp.mpf(0), lambda x: (1 + x*x)*mp.exp(-2*x*x)), 'constant': (lambda x: mp.mpf(1), lambda x: mp.mpf(0))}
    for nm, (F, Pi) in prof.items():
        mp.mp.dps = 25; e1 = 2*mp.pi*mp.quad(lambda x: (1 - x*x)/2*(Pi(x)**2 + mp.diff(F, x)**2)/2*2*mp.pi*x, [0, 1]); e2 = mp.pi/2*mp.quad(lambda x: F(x)**2*2*mp.pi*x, [0, 1]); mp.mp.dps = 260
        rat = []
        for n in (8, 16, 32):
            w = [mp.sqrt(2*mp.pi*s) for s in sites(n)]; rat.append(entropy(md(n), [a*F(s/n) for a, s in zip(w, sites(n))], [a*Pi(s/n)/n for a, s in zip(w, sites(n))])/n/(e1 + e2) - 1)
        check('disk formula, field ' + nm, abs(rat[2]) < 1e-3 and 1.7 < mp.log(rat[1]/rat[2], 2) < 2.3, 'relative errors ' + ' '.join(mp.nstr(t, 2) for t in rat))
        if e2 > 0: check('rejected: disk formula without the square of the field, ' + nm, abs((1 + rat[2])*(e1 + e2) - e1) > .1*(e1 + e2))
    # metric of the pulse, amplitude one: nu_inf = 1; fields in units 4 pi G3 = 1, so Phi = psi and nu = E/pi
    def read(T, n, a):
        s = []
        for m in (n - 1, n + 1):
            st = sites(m); w = [mp.sqrt(2*mp.pi*u) for u in st]; v = [pulse(mp.mpf(T), u/a) for u in st]; s.append(m*entropy(md(m), [w[i]*v[i][0] for i in range(m)], [w[i]*v[i][1]/a for i in range(m)]))
        return (s[1] - s[0])/(2*n)/(2*mp.pi**2) - pulse(mp.mpf(T), mp.mpf(n)/a)[0]**2/2   # (2 G3/pi)(1/R)d(R S)/dR - psi^2/2
    out = {}
    for T in (0, 1, 2):
        err = []
        for a in (4, 8, 16):
            e_ = [abs(read(T, int(x*a), a) - nu(mp.mpf(T), mp.mpf(x))) for x in (1, 1.5, 2, 2.5, 3)]; err.append(max(e_))
        check('metric function at T = %d from relative entropies' % T, err[2] < 6e-3 and 1.6 < mp.log(err[1]/err[2], 2) < 2.4, 'largest error %s for 4, 8, 16 sites per width' % ' '.join(mp.nstr(t, 2) for t in err))
        out[T] = [(n/A, float(read(T, n, A)), float(nu(mp.mpf(T), mp.mpf(n)/A))) for n in range(2, top, 2)]
    # reconstruction of the field itself from relative entropies between coherent states (polarization)
    n, a = 12, 6; st = sites(n); w = [mp.sqrt(2*mp.pi*u) for u in st]; fx = [w[i]*pulse(mp.mpf(1), st[i]/a)[0] for i in range(n)]; fp = [w[i]*pulse(mp.mpf(1), st[i]/a)[1]/a for i in range(n)]
    S = lambda x, p: entropy(md(n), x, p); un = lambda j: [mp.mpf(i == j) for i in range(n)]; z0 = [mp.mpf(0)]*n; sub = lambda u, v: [s - t for s, t in zip(u, v)]
    lin = mp.matrix([(S(fx, fp) + S(un(j), z0) - S(sub(fx, un(j)), fp))/2 for j in range(n)]); Gm = mp.matrix(n, n)
    for i in range(n):
        for j in range(n): Gm[i, j] = (S([s + t for s, t in zip(un(i), un(j))], z0) - S(un(i), z0) - S(un(j), z0))/2
    rec = mp.lu_solve(Gm, lin); check('field recovered from relative entropies between coherent states', max(abs(rec[i] - fx[i]) for i in range(n)) < mp.mpf(10)**-40)
    json.dump(out, open('information_data.json', 'w'))
    print('information.py: %d passed, %d failed' % (ok, bad)); sys.exit(bad > 0)
