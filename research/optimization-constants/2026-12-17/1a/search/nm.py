"""Nelder-Mead minimax over split polynomial coefficients (units 1e-7).
Usage: python3 -I nm.py feats.npz P g0 g1 ..."""
import sys, numpy as np
from scipy.optimize import minimize

Z = np.load(sys.argv[1])
P = int(sys.argv[2])
pairs_all = [tuple(x) for x in Z['pairs']]
sel = [j for j, (p, q) in enumerate(pairs_all) if q <= P]
pairs = [pairs_all[j] for j in sel]
SC = 1e-7
A0 = np.concatenate([Z['e0'], Z['o0']])
LIN = np.concatenate([Z['Ee'][: P + 1] * SC, np.zeros((P + 1, len(Z['o0'])))], axis=1)
QU = np.concatenate([Z['Qe'][sel], Z['Qo'][sel]], axis=1) * SC * SC
del Z

def vals(g, A0=A0, LIN=LIN, QU=QU):
    pv = np.array([g[p] * g[q] for p, q in pairs])
    return A0 + g @ LIN + pv @ QU

g = np.zeros(P + 1)
g[: len(sys.argv) - 3] = [float(x) for x in sys.argv[3:]]
best = (vals(g).max(), g.copy())
print('start', best, flush=True)
for rnd in range(6):
    v = vals(best[1])
    K = min(len(v), 1500000)
    idx = np.argpartition(-v, K)[:K]
    a0, li, qu = A0[idx], LIN[:, idx], QU[:, idx]
    f = lambda x: vals(x, a0, li, qu).max() * 1e15
    step = 0.3 / (rnd + 1)
    simplex = [best[1]] + [best[1] + step * np.eye(P + 1)[i] for i in range(P + 1)]
    r = minimize(f, best[1], method='Nelder-Mead',
                 options=dict(initial_simplex=np.array(simplex), xatol=1e-5, fatol=1e-6, maxiter=4000))
    Fall = vals(r.x).max()
    print('round', rnd, 'sub', r.fun / 1e15, 'all', Fall, 'g', repr(r.x.tolist()), flush=True)
    if Fall < best[0]:
        best = (Fall, r.x.copy())
print('FINAL', repr(best[1].tolist()), best[0])
