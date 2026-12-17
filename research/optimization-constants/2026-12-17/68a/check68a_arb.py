#!/usr/bin/env python3
"""Independent check of a C_68a lower-bound certificate (Wikstrom-type radial/kernel certificate).

Written separately from verify_c68a_*.py: ball arithmetic (FLINT/Arb via python-flint), its own
enclosure of Phi, its own tail arguments (no r1/r2 window), and a point-by-point sweep of every degree.

Conditions certified, for all integers k >= 0 (q = c^2):
  A_k = sum_i w_i t_i^k + nu(k) - R^{k+1}/(k+1)                                  > 0
  B_k = J_k + R^{k+1}/(k+1) - sum_i w_i beta(t_i) t_i^k - nu(k)                     > 0
  nu(k) = sum_j v_j (1+s_j) q^k / (q^k + s_j),
  J_k = gamma_R (1 - R^{k+1}(1 + (k+1)(1-R))) / ((k+1)(k+2)),
  Phi(x) = prod_{n>=0} (1 - x q^n)/(1 + x q^n), kappa = Phi(c)^2,
  sigma(t) = kappa (1-t)/(1+t) Phi(q t) Phi(q/t), beta = (1-sigma)/(1+sigma),
  kappa_R = kappa/2 Phi(q R) Phi(q/R), gamma_R = 2 kappa_R / (1 + kappa_R (1-R)).
Usage: python3 -I check68a_arb.py CERT.json [--c c] [--scale-radial num/den]   (exit 0 iff certified)
"""
import sys, json, time
from flint import arb, fmpq, ctx
ctx.prec = 320

def Q(s):
    s = s.strip(); neg = s.startswith('-'); s = s.lstrip('+-')
    e = 0
    if 'e' in s.lower():
        m, ex = s.lower().split('e'); s = m; e = int(ex)
    if '.' in s:
        a, b = s.split('.'); e -= len(b); s = a + b
    n = int(s)
    v = fmpq(n) * (fmpq(10) ** e if e >= 0 else fmpq(1, 10 ** (-e)))
    return -v if neg else v

def A_(x): return arb(x)

def Phi(x, q, N=400):
    # x in (0,1], q in (0,1). Product of first N factors times tail in [exp(-T), 1],
    # T = 2 x q^N / ((1-q)(1-(x q^N)^2)) >= sum_{n>=N} 2 artanh(x q^n).
    p = arb(1); qn = arb(1)
    for _ in range(N):
        y = x * qn; p *= (1 - y) / (1 + y); qn *= q
    yN = x * qn
    T = 2 * yN / ((1 - q) * (1 - yN * yN))
    assert T.upper() < 1e-50
    Tu = T.upper()
    return p * arb(1 - Tu / 2, Tu / 2)

def certify(c, R, rad, ker, verbose=True):
    q = c * c
    assert rad[0][0] == q and rad[-1][0] == R, "first atom must be q=c^2, last must be R"
    for t, w in rad: assert q <= t <= R and w > 0
    for s, v in ker: assert s > 0 and v > 0
    aq = A_(q); aR = A_(R); ac = A_(c)
    kap = Phi(ac, aq) ** 2
    ts = [A_(t) for t, _ in rad]; ws = [A_(w) for _, w in rad]
    betas = []
    for (t, _), at in zip(rad, ts):
        if t == q:
            betas.append(arb(1))   # Phi(q/t) = Phi(1) contains the factor (1-1) = 0, so sigma = 0
            continue
        sig = kap * (1 - at) / (1 + at) * Phi(aq * at, aq) * Phi(aq / at, aq)
        betas.append((1 - sig) / (1 + sig))
    kR = kap / 2 * Phi(aq * aR, aq) * Phi(aq / aR, aq)
    gam = 2 * kR / (1 + kR * (1 - aR))
    C = sum((A_(v) * (1 + A_(s)) / A_(s) for s, v in ker), arb(0))
    wR = rad[-1][1]
    # Tail A: for k >= kA, A_k >= w_R R^k - R^{k+1}/(k+1) > 0 iff (k+1) w_R > R.
    kA = int(R / wR)
    while not ((kA + 1) * wR > R): kA += 1
    # Tail B (own argument): B_k >= [gam g(k) - (k+1)(k+2)(sum_i w_i max(beta_i,0) t_i^k + C q^k)]/((k+1)(k+2)),
    # g(k) = 1 - R^{k+1}(1+(k+1)(1-R)) is nondecreasing in k, and (k+1)(k+2) t^k is nonincreasing for
    # k >= kB whenever t <= (kB+1)/(kB+3). So the bracket at kB > 0 gives B_k > 0 for all k >= kB.
    kB = 2000000
    assert R <= fmpq(kB + 1, kB + 3)
    bplus = [b if b.lower() > 0 else (arb(0) if b.upper() <= 0 else None) for b in betas]
    assert all(x is not None for x in bplus)
    g = 1 - aR ** (kB + 1) * (1 + (kB + 1) * (1 - aR))
    rhs = (kB + 1) * (kB + 2) * (sum((w * b * t ** kB for w, b, t in zip(ws, bplus, ts)), arb(0)) + C * aq ** kB)
    tailB = gam * g - rhs
    assert tailB > 0, "tail B fails"
    K_end = max(kA - 1, kB)
    K1 = 1462
    wb = [w * b for w, b in zip(ws, betas)]
    tp = [arb(1)] * len(ts)
    qk = arb(1); Rk1 = aR
    minA = (None, -1); minB = (None, -1)
    sv = [(A_(s), A_(v) * (1 + A_(s))) for s, v in ker]
    t0 = time.time()
    for k in range(0, K_end + 1):
        tau = Rk1 / (k + 1)
        S = sum(w * p for w, p in zip(ws, tp))
        Sb = sum(x * p for x, p in zip(wb, tp))
        if k < K1:
            nu = sum((vv * qk / (qk + s) for s, vv in sv), arb(0))
            nu_lo = nu; nu_hi = nu
        else:
            nu_lo = arb(0); nu_hi = C * qk
        J = gam * (1 - Rk1 * (1 + (k + 1) * (1 - aR))) / ((k + 1) * (k + 2))
        if k < kA:
            a = (S + nu_lo - tau) / tau
            if not (a > 0): return False, f"A_{k} not certified positive"
            if minA[0] is None or a.lower() < minA[0]: minA = (a.lower(), k)
        if k <= kB:
            b = (J + tau - Sb - nu_hi) / tau
            if not (b > 0): return False, f"B_{k} not certified positive"
            if minB[0] is None or b.lower() < minB[0]: minB = (b.lower(), k)
        tp = [p * t for p, t in zip(tp, ts)]
        qk *= aq; Rk1 *= aR
        if verbose and k % 500000 == 0 and k: print(f"  ... k={k} ({time.time()-t0:.0f}s)", flush=True)
    return True, dict(kA=kA, kB=kB, gamma=gam.str(12), tailB=tailB.str(6), minA=minA, minB=minB)

if __name__ == '__main__':
    d = json.load(open(sys.argv[1]))
    c = Q(d['c']); R = Q(d['R'])
    rad = [(Q(a['t']), Q(a['weight'])) for a in d['radial_atoms']]
    ker = [(Q(a['s']), Q(a['weight'])) for a in d['kernel_atoms']]
    args = sys.argv[2:]
    if '--c' in args:   # negative control: claim a larger c on the same atoms (first atom moves to c^2)
        c = Q(args[args.index('--c') + 1]); rad = [(c * c, rad[0][1])] + rad[1:]
    if '--scale-radial' in args:
        f = Q(args[args.index('--scale-radial') + 1]) if '/' not in args[args.index('--scale-radial') + 1] else fmpq(*map(int, args[args.index('--scale-radial') + 1].split('/')))
        rad = [(t, w * f) for t, w in rad]
    if '--drop-kernel' in args:
        ker = ker[1:]
    print(f"c = {c}  R = {R}  radial atoms {len(rad)}  kernel atoms {len(ker)}", flush=True)
    ok, info = certify(c, R, rad, ker)
    print(("CERTIFIED: " if ok else "REJECTED: ") + str(info), flush=True)
    sys.exit(0 if ok else 1)
