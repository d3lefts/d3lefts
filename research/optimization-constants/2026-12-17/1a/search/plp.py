"""Cutting-plane LP for the polish: min t s.t. r0_k + 2 sum_b a_b (F_kb - s_b) <= t, |a_b| <= R.
Usage: python3 -I plp.py pf.npz R out.npy"""
import sys, numpy as np
from scipy.optimize import linprog

Z = np.load(sys.argv[1]); R = float(sys.argv[2]); out = sys.argv[3]
r0, F, s = Z['r0'], Z['F'], Z['s']
G = 2 * (F - s[None, :])          # (m, nb)
m, nb = G.shape
SC = 1e-14                         # a = SC * y
act = np.argsort(-r0)[:5000]
y = np.zeros(nb)
for it in range(60):
    A = np.hstack([G[act] * SC * 1e14, -np.ones((len(act), 1))])
    c = np.zeros(nb + 1); c[-1] = 1.0
    res = linprog(c, A_ub=A, b_ub=-r0[act] * 1e14,
                  bounds=[(-R / SC, R / SC)] * nb + [(None, None)], method='highs')
    assert res.status == 0, res.message
    y = res.x[:nb]; t = res.x[-1] / 1e14
    v = r0 + G @ (y * SC)
    viol = np.nonzero(v > t + 1e-19)[0]
    print(it, 'lp t', t, 'true max', v.max(), 'violated', len(viol), 'act', len(act), flush=True)
    if len(viol) == 0:
        break
    add = viol[np.argsort(-v[viol])[:20000]]
    act = np.union1d(act, add)
np.save(out, y * SC)
print('model gain (relative)', v.max(), 'max|a|', np.abs(y * SC).max())
