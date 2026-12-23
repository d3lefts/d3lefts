"""Exact rounded polynomial split (integers only).

Usage: python3 -I polysplit.py in.bin out.bin D c0 c1 ... cP
Each height w_j (j = 0..n-1) becomes (w_j + d_j, w_j - d_j) with
  d_j = round(w_j * sum_p c_p (j/n)^p / D),  ties away from zero,
computed exactly as integer division. Requires |d_j| <= w_j (children nonnegative).
"""
import sys, array

def main():
    src, dst, D = sys.argv[1], sys.argv[2], int(sys.argv[3])
    c = [int(x) for x in sys.argv[4:]]
    assert D > 0 and c
    assert sys.byteorder == 'little'
    w = array.array('Q'); w.frombytes(open(src, 'rb').read())
    n = len(w); P = len(c) - 1
    den = D * n ** P
    out = array.array('Q', bytes(16 * n))
    np_ = [n ** (P - p) for p in range(P + 1)]
    for j in range(n):
        x = w[j]
        if x == 0:
            continue
        num = 0; jp = 1
        for p in range(P + 1):
            num += c[p] * jp * np_[p]
            jp *= j
        t = x * num
        q = (abs(t) * 2 + den) // (2 * den)   # round half away from zero
        d = q if t >= 0 else -q
        assert 0 <= x - d and x + d < 2 ** 64
        out[2 * j] = x + d
        out[2 * j + 1] = x - d
    open(dst, 'wb').write(out.tobytes())

if __name__ == '__main__':
    main()
