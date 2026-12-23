"""Build float features for a rounded polynomial split of a step witness.

Usage: python3 -I feat.py heights.bin conv.bin P out.npz
heights: n little-endian uint64; conv: exact w*w as 2n-1 little-endian uint128 (from score_cs).
Split: d_j = round(g(x_j) w_j), x_j = j/n, g(x) = sum_p gamma_p t^p with t = 2x-1.
Children (w_j+d_j, w_j-d_j). New autoconvolution:
  even 2k : C_k + C_{k-1} + 2(E_k - E_{k-1}) + Q_k + Q_{k-1}
  odd 2k+1: 2 C_k - 2 Q_k
E = w*d (linear in gamma), Q = d*d (quadratic). Features are stored relative to 2M.
"""
import sys, numpy as np

def main():
    hp, cp, P, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    w = np.fromfile(hp, dtype='<u8')
    n = len(w)
    raw = np.fromfile(cp, dtype='<u8')
    assert len(raw) == 2 * (2 * n - 1)
    lo, hi = raw[0::2], raw[1::2]
    del raw
    k0 = int(np.argmax(hi.astype(np.float64) * 2.0**64 + lo.astype(np.float64)))
    Mhi, Mlo = int(hi[k0]), int(lo[k0])
    # exact max: compare among those with max hi
    cand = np.nonzero(hi == hi.max())[0]
    best = max(cand, key=lambda i: (int(hi[i]) << 64) | int(lo[i]))
    k0 = int(best); M = (int(hi[k0]) << 64) | int(lo[k0])
    Mhi, Mlo = M >> 64, M & ((1 << 64) - 1)
    # D_k = C_k - M as float, accurate in absolute terms
    Dc = (hi.astype(np.int64) - Mhi).astype(np.float64) * 2.0**64 + (lo.astype(np.float64) - float(Mlo))
    del lo, hi
    Mf = float(M)
    L = 2 * n  # even indices k = 0..2n-1 ; C_{-1}=C_{2n-1}=0
    Cm = np.concatenate([Dc, [-Mf]])          # C_k - M, k=0..2n-1
    Cm1 = np.concatenate([[-Mf], Dc])          # C_{k-1} - M
    even0 = (Cm + Cm1) / (2 * Mf)              # (C_k + C_{k-1} - 2M)/(2M)
    odd0 = Dc / Mf                              # (2C_k - 2M)/(2M), k=0..2n-2
    del Cm, Cm1
    ev = np.nonzero(even0 > -float(sys.argv[5]) if len(sys.argv) > 5 else even0 > -4e-6)[0]
    od = np.nonzero(odd0 > -1e-11)[0]
    print('n', n, 'M', M, 'even cand', len(ev), 'odd cand', len(od), flush=True)
    t = 2.0 * np.arange(n, dtype=np.float64) / n - 1.0
    wf = w.astype(np.float64) / 2.0**50
    sc = 2.0**100 / (2 * Mf)  # conv of wf scaled back, relative to 2M
    nfft = 1 << int(np.ceil(np.log2(2 * n)))
    W = [np.fft.rfft(wf * t**p, nfft) for p in range(P + 1)]
    W0 = W[0]
    feats = {}
    # E-part for even: 2(m_p(k) - m_p(k-1)), m_p = w * (w t^p)
    Ee = np.zeros((P + 1, len(ev)))
    for p in range(P + 1):
        m = np.fft.irfft(W0 * W[p], nfft)[: 2 * n] * sc  # index 0..2n-1 (2n-1 is 0)
        m[2 * n - 1] = 0.0
        mm1 = np.concatenate([[0.0], m[:-1]])
        Ee[p] = 2 * (m[ev] - mm1[ev])
    # Q-parts
    pairs = [(p, q) for p in range(P + 1) for q in range(p, P + 1)]
    Qe = np.zeros((len(pairs), len(ev)))
    Qo = np.zeros((len(pairs), len(od)))
    for j, (p, q) in enumerate(pairs):
        T = np.fft.irfft(W[p] * W[q], nfft)[: 2 * n] * sc
        T[2 * n - 1] = 0.0
        f = 1.0 if p == q else 2.0
        Tm1 = np.concatenate([[0.0], T[:-1]])
        Qe[j] = f * (T[ev] + Tm1[ev])
        Qo[j] = -2 * f * T[od]
    np.savez(out, n=n, M=str(M), ev=ev, od=od, e0=even0[ev], o0=odd0[od], Ee=Ee, Qe=Qe, Qo=Qo,
             pairs=np.array(pairs))

if __name__ == '__main__':
    main()
