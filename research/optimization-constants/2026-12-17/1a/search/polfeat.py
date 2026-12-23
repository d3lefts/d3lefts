"""Features for an LP polish of a step witness h (n cells).

Perturbation delta_j = round(h_j * sum_b a_b phi_b(j)), phi_b = hat on nodes j = b*L (L = n/K),
and psi_b = (-1)^j phi_b (alternating). First-order relative change of the bound at knot k:
  r_k(a) = (C_k - M)/M + 2 sum_b a_b (F_kb - s_b),  F_kb = (h * h phi_b)_k / M,  s_b = sum_j h_j phi_b(j) / S.
Usage: python3 -I polfeat.py h.bin conv.bin K tau out.npz
"""
import sys, numpy as np, scipy.fft as sf

hp, cp, K, tau, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
h = np.fromfile(hp, dtype='<u8'); n = len(h); assert n % K == 0; L = n // K
raw = np.fromfile(cp, dtype='<u8'); lo, hi = raw[0::2], raw[1::2]; del raw
cand = np.nonzero(hi == hi.max())[0]
k0 = int(max(cand, key=lambda i: (int(hi[i]) << 64) | int(lo[i])))
M = (int(hi[k0]) << 64) | int(lo[k0]); Mhi, Mlo = M >> 64, M & ((1 << 64) - 1)
r0 = ((hi.astype(np.int64) - Mhi).astype(np.float64) * 2.0**64 + (lo.astype(np.float64) - float(Mlo))) / float(M)
del lo, hi
T = np.nonzero(r0 >= -tau)[0]
print('n', n, 'K', K, 'top set', len(T), flush=True)
hf = h.astype(np.float64)
Sf = float(sum(h.tolist()))
nfft = 1 << int(np.ceil(np.log2(2 * n)))
H = sf.rfft(hf / 2.0**50, nfft, workers=4)
sc = 2.0**100 / float(M)
j = np.arange(n)
alt = np.where(j % 2 == 0, 1.0, -1.0)
nb = 2 * (K + 1)
F = np.zeros((len(T), nb))
s = np.zeros(nb)
for b in range(K + 1):
    lo_, hi_ = max(0, (b - 1) * L), min(n, (b + 1) * L)
    phi = np.zeros(n)
    jj = j[lo_:hi_]
    phi[lo_:hi_] = 1.0 - np.abs(jj - b * L) / L
    for t, base in enumerate((phi, phi * alt)):
        col = 2 * b + t
        v = hf * base
        s[col] = v.sum() / Sf
        conv = sf.irfft(H * sf.rfft(v / 2.0**50, nfft, workers=4), nfft, workers=4)
        F[:, col] = conv[T] * sc
    if b % 16 == 0:
        print('basis', b, flush=True)
np.savez(out, T=T, r0=r0[T], F=F, s=s, K=K, n=n, M=str(M))
