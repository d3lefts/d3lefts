"""Exact checks for Theorem 14.2 / Corollary 14.3 (synchronized amplification).

Python 3 standard library only; exact integer and F_2 arithmetic.
Recomputes everything from the generator rows of C_22 printed in Theorem 13.1.

  1. Seed hypotheses of Theorem 14.2 for C_22 with a = 9 and h = x_7.
  2. Code parameters of E_2 = C_22^<2>.
  3. Lemma 14.1: for 275 random symmetric forms B on V^m (55 for each m = 1..5,
     seed 20261209), the number of tuples in I^m satisfying (5) is odd.
"""
import random
from itertools import combinations, product

ROWS = ['0000000001110110001001', '0011100001101110100011', '1000010000111101101011',
        '0110000000010011111111', '0110000000001111100111', '0001110000000000011111',
        '0000001111111111111111']
N, R = 22, 7
PAIRS = [(65, 1), (68, 3), (72, 32), (81, 60), (93, 27), (98, 46), (126, 43)]
H_BIT = 6  # h = x_7 is message bit index 6


def par(x):
    return bin(x).count('1') & 1


def wt(x):
    return bin(x).count('1')


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def span(vectors):
    s = {0}
    for v in vectors:
        if v not in s:
            s |= {a ^ v for a in s}
    return s


# Rows as integers with coordinate j (1-based) at bit j-1.
rows = [int(r[::-1], 2) for r in ROWS]
cw = [0] * (1 << R)
for x in range(1, 1 << R):
    b = x & -x
    cw[x] = cw[x ^ b] ^ rows[b.bit_length() - 1]
ell = [sum(((rows[i] >> j) & 1) << i for i in range(R)) for j in range(N)]  # coordinate functionals


def costs(g):
    """s(g, lambda) for all characters lambda, by BFS in V* (Lemma 8.2(c) / 8.4)."""
    supp = [j for j in range(N) if cw[g] >> j & 1]
    W = span([ell[j] for j in supp])
    outside = [ell[j] for j in range(N) if not cw[g] >> j & 1]
    d = {w: 0 for w in W}
    frontier = list(W)
    while frontier:
        nxt = []
        for a in frontier:
            for t in outside:
                b = a ^ t
                if b not in d:
                    d[b] = d[a] + 1
                    nxt.append(b)
        frontier = nxt
    assert len(d) == 1 << R
    return {lam: len(supp) + c for lam, c in d.items()}


S = [costs(g) for g in range(1 << R)]
eta = [max(S[g].values()) for g in range(1 << R)]
H = [x for x in range(1 << R) if not x >> H_BIT & 1]
Hset = set(H)

# ---- 1. seed hypotheses -------------------------------------------------------
assert len(set(cw)) == 1 << R, 'rank'
assert min(wt(c) for c in cw[1:]) == 5, 'minimum distance'
assert eta[0] == 3, 'cr D = eta(0) = 3'
assert ell[6] == 1 << H_BIT and S[0][1 << H_BIT] == 1, 'x_7 is the 7th coordinate functional, s(0,x_7)=1'
for k in (8, 9):
    assert span([g for g in range(1, 1 << R) if eta[g] <= k]) == Hset, 'C_8 = C_9 = H'
assert min(wt(cw[g]) for g in range(1 << R) if g not in Hset) == 9, 'every g outside H has weight >= 9'
for g, v in PAIRS:
    assert g not in Hset and v in Hset and wt(cw[g]) == 9 and eta[g] == 10
    V9 = {lam for lam, c in S[g].items() if c <= 9}
    assert V9 == {lam for lam in range(1 << R) if not par(lam & v)}, 'V_9(g_i) = v_i^perp'
for g in range(1 << R):
    if g not in Hset and g not in dict(PAIRS):
        assert min(S[g].values()) > 9, 'V_9(g) empty for other g outside H'
A = [[0] * R for _ in range(R)]
for g, v in PAIRS:
    for a in range(R):
        for b in range(R):
            A[a][b] ^= (g >> a & 1) & (v >> b & 1)
assert all(A[a][b] == A[b][a] for a in range(R) for b in range(R)) and all(A[a][a] == 0 for a in range(R)), 'A alternating'
assert len(PAIRS) % 2 == 1


def dual_rank(k, cols, n):
    ws = [sum(1 << j for j in Sset) for w in range(1, k + 1)
          for Sset in combinations(range(n), w) if not _xor(cols[j] for j in Sset)]
    return rank(ws)


def _xor(it):
    a = 0
    for t in it:
        a ^= t
    return a


assert dual_rank(3, ell, N) < N - R == dual_rank(4, ell, N), 'h_D = 4'


def f(x):
    x1, x2, x3, x4, x5, x6, x7 = [(x >> i) & 1 for i in range(7)]
    return (x2 * x6 * (x4 ^ x7) ^ x2 * (x1 ^ x4) * (x1 ^ x5) ^ x3 * x6 * (x1 ^ x5 ^ x6)
            ^ x1 * x7 ^ x3 * x6 ^ x6 * x7)


visible = 0
for g, v in PAIRS:
    for lam in range(1 << R):
        if par(lam & v):
            continue
        visible += 1
        on_H = sum((-1) ** (par(lam & x) ^ f(x) ^ f(x ^ g)) for x in H)
        off_H = sum((-1) ** (par(lam & x) ^ f(x) ^ f(x ^ g)) for x in range(1 << R) if x not in Hset)
        assert on_H == 0 and off_H == 0
assert visible == 448
print('seed hypotheses for a = 9: rank 7, d = 5, cr D = 3, s(0,x7) = 1, C8 = C9 = H, eta(g_i) = 10,'
      ' V9(g_i) = v_i^perp, A alternating, hD = 4; half-coset sums of psi_f vanish on both cosets'
      ' for all', visible, 'visible characters: PASS')

# ---- 2. E_2 parameters ----------------------------------------------------------
rows2 = [rows[i] for i in range(6)] + [rows[i] << N for i in range(6)] + [rows[6] | (rows[6] << N)]
r2, n2 = 13, 2 * N
cw2 = [0] * (1 << r2)
for x in range(1, 1 << r2):
    b = x & -x
    cw2[x] = cw2[x ^ b] ^ rows2[b.bit_length() - 1]
assert len(set(cw2)) == 1 << r2
cols2 = [sum(((rows2[i] >> j) & 1) << i for i in range(r2)) for j in range(n2)]
assert min(wt(c) for c in cw2[1:]) == 5
assert min(wt(cw2[x]) for x in range(1 << r2) if x >> 12 & 1) == 18
assert dual_rank(3, cols2, n2) < n2 - r2 == dual_rank(4, cols2, n2)
print('E_2: [44, 13, 5], dual generated in weight 4 but not 3, common-bit-1 words of weight >= 18: PASS')

# ---- 3. Lemma 14.1 parity ---------------------------------------------------------
rng = random.Random(20261209)
counts = []
for m in range(1, 6):
    d = R * m
    for _ in range(55):
        B = [0] * d  # B[a] = row a as bitmask
        for a in range(d):
            for b in range(a, d):
                if rng.getrandbits(1):
                    B[a] |= 1 << b
                    B[b] |= 1 << a
        # w[i][a] = B (e_i v_a) as a bitmask over the d coordinates of V^m
        w = []
        for i in range(m):
            row = []
            for _, v in PAIRS:
                vec = v << (R * i)
                col = 0
                for a in range(d):
                    if par(B[a] & vec):
                        col |= 1 << a
                row.append(col)
            w.append(row)
        count = 0
        for tup in product(range(len(PAIRS)), repeat=m):
            g = 0
            for i, a in enumerate(tup):
                g |= PAIRS[a][0] << (R * i)
            if all(not par(g & w[i][tup[i]]) for i in range(m)):
                count += 1
        counts.append((m, count))
assert len(counts) == 275 and all(c % 2 == 1 for _, c in counts)
print('Lemma 14.1: 275 random symmetric forms, m = 1..5, every count odd (min %d, max %d): PASS'
      % (min(c for _, c in counts), max(c for _, c in counts)))
