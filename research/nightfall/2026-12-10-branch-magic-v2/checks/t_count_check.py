"""Exact checks for Theorem 13.4 (least hiding T-count on C_22 is 9).

Python 3 standard library only; exact integer arithmetic (Z_8 phases are handled
as exponent counts, so no floating point is used).

  1. The witness zeta_c of Theorem 13.4 through the conditions of Theorem 11.5.
  2. The same witness directly through the Z_8 four-point equations, and the
     vanishing of its 448 visible cross coherences.
  3. Only I = P has A_I alternating.
  4. Exhaustive lower bound: no third-level solution has |O| <= 8.
"""
from itertools import combinations

R = 7
PAIRS = [(65, 1), (68, 3), (72, 32), (81, 60), (93, 27), (98, 46), (126, 43)]


def par(x):
    return bin(x).count('1') & 1


Y = [[y for y in range(1, 1 << R) if par(y & g) and par(y & v)] for g, v in PAIRS]
assert all(len(Yi) == 32 for Yi in Y)

O = [3, 17, 27, 31, 32, 39, 49, 85, 88]
E2 = [119, 122]
c = {y: 1 for y in O}
c.update({y: 2 for y in E2})


def xor(it):
    a = 0
    for t in it:
        a ^= t
    return a


# ---- 1. Theorem 11.5 conditions for the witness ------------------------------------
m = []
for Yi in Y:
    inter = [y for y in O if y in Yi]
    assert len(inter) % 2 == 0 and xor(inter) == 0, 'condition (i)'
    m.append(len(inter) // 2)
assert m == [3, 0, 0, 0, 0, 3, 3] and sum(m) % 2 == 1
e = {y: (c[y] // 2) % 2 for y in c}  # c_y = o_y + 2 e_y mod 4
for Yi, mi in zip(Y, m):
    assert sum(e.get(y, 0) for y in Yi) % 2 == (1 + mi) % 2, 'condition (ii)'
print('witness: |O| = 9, (m_i) =', m, ', conditions (i) and (ii) of Theorem 11.5: PASS')


# ---- 2. direct Z_8 check -------------------------------------------------------------
def p(x):
    return sum(cy * par(y & x) for y, cy in c.items())


for g, v in PAIRS:
    for x in range(1 << R):
        assert (p(x) - p(x ^ g) - p(x ^ v) + p(x ^ g ^ v)) % 8 == 4
H = [x for x in range(1 << R) if not x >> 6 & 1]
visible = 0
for g, v in PAIRS:
    for lam in range(1 << R):
        if par(lam & v):
            continue
        visible += 1
        # alpha = sum_{x in H} (-1)^{lam(x)} omega^{p(x) - p(x+g)}; count exponents mod 8
        cnt = [0] * 8
        for x in H:
            k = (p(x) - p(x ^ g) + 4 * par(lam & x)) % 8
            cnt[k] += 1
        # omega^4 = -1 and 1, omega, omega^2, omega^3 are a Q-basis of Q(omega)
        assert all(cnt[j] == cnt[j + 4] for j in range(4))
assert visible == 448
print('witness: all second differences = 4 mod 8; all', visible, 'visible cross coherences vanish: PASS')

# ---- 3. alternating sums -------------------------------------------------------------
alternating = []
for size in range(1, len(PAIRS) + 1):
    for I in combinations(range(len(PAIRS)), size):
        A = [[0] * R for _ in range(R)]
        for i in I:
            g, v = PAIRS[i]
            for a in range(R):
                for b in range(R):
                    A[a][b] ^= (g >> a & 1) & (v >> b & 1)
        if all(A[a][b] == A[b][a] for a in range(R) for b in range(R)) and all(A[a][a] == 0 for a in range(R)):
            alternating.append(I)
assert alternating == [tuple(range(7))]
print('only I = P has A_I alternating: PASS')

# ---- 4. exhaustive lower bound -------------------------------------------------------
# Syndrome: for each Y_j an eight-bit field (membership bit, then the 7-bit vector y).
# A set has zero syndrome iff every intersection with a Y_j has even size and zero sum.
SIG = {}
for y in range(1, 1 << R):
    s = 0
    for j, Yj in enumerate(Y):
        if y in Yj:
            s |= ((y << 1) | 1) << (8 * j)
    SIG[y] = s
total = 0
found = set()
for i, Yi in enumerate(Y):
    outside = [y for y in range(1, 1 << R) if y not in Yi]
    small = {}
    for E in [()] + [(a,) for a in outside] + list(combinations(outside, 2)):
        small.setdefault(xor(SIG[a] for a in E), []).append(E)
    mask = 0xFF << (8 * i)
    per_i = 0
    for S in combinations(Yi, 6):
        s = SIG[S[0]] ^ SIG[S[1]] ^ SIG[S[2]] ^ SIG[S[3]] ^ SIG[S[4]] ^ SIG[S[5]]
        if s & mask:
            continue
        per_i += 1
        for E in small.get(s, []):
            found.add(tuple(sorted(S + E)))
    assert per_i == 27776
    total += per_i
assert total == 194432
assert len(found) == 6 and all(len(Oc) == 8 for Oc in found)
for Oc in sorted(found):
    mc = [len(set(Oc) & set(Yj)) // 2 for Yj in Y]
    incidence = sum(len(set(Oc) & set(Yj)) for Yj in Y)
    assert sum(mc) == 8 and incidence % 4 == 0, 'fails the total-incidence condition'
    print('  zero syndrome, excluded:', Oc, 'm =', mc, 'total incidence', incidence, '= 0 mod 4')
print('lower bound: 194,432 zero-sum six-subsets (27,776 per Y_i); exactly 6 zero-syndrome sets,'
      ' all of size 8, all excluded by the mod-4 condition; no hiding memory of T-count <= 8: PASS')
