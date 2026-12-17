"""Exact hat-basis polish (integers only).

Usage: python3 -I applypol.py in.bin out.bin coeffs.json
coeffs.json: {"K": K, "D": D, "A": [A_0, ..., A_{2K+1}]} (integers).
With L = n/K and hat_b(j) = max(0, L - |j - b L|), b = 0..K:
  num_j = sum_b A_{2b} hat_b(j) + (-1)^j sum_b A_{2b+1} hat_b(j)
  h'_j  = h_j + round(h_j * num_j / (D L)),  ties away from zero.
"""
import sys, json, array
import numpy as np

def main():
    src, dst, cf = sys.argv[1], sys.argv[2], sys.argv[3]
    P = json.loads(open(cf).read())
    K, D, A = int(P['K']), int(P['D']), [int(x) for x in P['A']]
    assert len(A) == 2 * (K + 1) and D > 0
    assert sys.byteorder == 'little'
    h = array.array('Q'); h.frombytes(open(src, 'rb').read())
    n = len(h); assert n % K == 0; L = n // K
    j = np.arange(n, dtype=np.int64)
    sm = np.zeros(n, dtype=np.int64); al = np.zeros(n, dtype=np.int64)
    for b in range(K + 1):
        lo, hi = max(0, (b - 1) * L), min(n, (b + 1) * L)
        hat = L - np.abs(j[lo:hi] - b * L)
        assert abs(A[2 * b]) < 2**40 and abs(A[2 * b + 1]) < 2**40 and L < 2**22
        sm[lo:hi] += A[2 * b] * hat
        al[lo:hi] += A[2 * b + 1] * hat
    sign = np.where(j % 2 == 0, 1, -1)
    tot = (sm + sign * al).tolist()
    den = D * L
    out = array.array('Q', bytes(8 * n))
    for i in range(n):
        x = h[i]
        t = x * tot[i]
        q = (abs(t) * 2 + den) // (2 * den)
        y = x + q if t >= 0 else x - q
        assert 0 <= y < 2**64
        out[i] = y
    open(dst, 'wb').write(out.tobytes())

if __name__ == '__main__':
    main()
