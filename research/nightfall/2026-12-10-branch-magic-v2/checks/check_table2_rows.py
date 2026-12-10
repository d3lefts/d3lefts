"""Exact replay of the finite rows of Table 2: h_D, cr D, h_eta and Q_Cl.

Python 3 standard library only; exact F_2 arithmetic. Q_Cl is computed by
enumerating every symmetric bilinear form beta on V: for fixed beta, the
maximum over nonzero h of min{ s(g, beta(g,.)) : h(g) = 1 } equals the least k
such that { g : s(g, beta(g,.)) <= k } spans V.
"""
from itertools import combinations


def popc(x):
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


def invariants(rows):
    n, r = len(rows[0]), len(rows)
    R = [int(s[::-1], 2) for s in rows]  # coordinate j at bit j-1
    M = 1 << r
    cw = [0] * M
    for x in range(1, M):
        b = x & -x
        cw[x] = cw[x ^ b] ^ R[b.bit_length() - 1]
    assert len(set(cw)) == M, 'rank deficient'
    ell = [sum(((R[i] >> j) & 1) << i for i in range(r)) for j in range(n)]
    # visibility costs s(g, lam) by the subset recurrence of the appendix
    S = []
    for g in range(M):
        d = [n + 1] * M
        d[0] = 0
        for j, a in enumerate(ell):
            w = 0 if cw[g] >> j & 1 else 1
            d = [min(d[z], d[z ^ a] + w) for z in range(M)]
        S.append([popc(cw[g]) + z for z in d])
    eta = [max(row) for row in S]
    heta = next(k for k in range(n + 1) if rank(g for g in range(1, M) if eta[g] <= k) == r)
    crD = eta[0]
    hD = 0
    if n > r:
        checks = []
        for k in range(1, n + 1):
            for T in combinations(range(n), k):
                acc = 0
                for j in T:
                    acc ^= ell[j]
                if acc == 0:
                    checks.append(sum(1 << j for j in T))
            if rank(checks) == n - r:
                hD = k
                break
    pairs = [(i, j) for i in range(r) for j in range(i, r)]
    qcl = 0
    for bits in range(1 << len(pairs)):
        B = [0] * r
        for t, (i, j) in enumerate(pairs):
            if bits >> t & 1:
                B[i] |= 1 << j
                B[j] |= 1 << i
        lam = [0] * M
        for g in range(1, M):
            b = g & -g
            lam[g] = lam[g ^ b] ^ B[b.bit_length() - 1]
        order = sorted(range(1, M), key=lambda g: S[g][lam[g]])
        basis = {}
        need = r
        for g in order:
            v = g
            while v:
                p = v.bit_length() - 1
                if p in basis:
                    v ^= basis[p]
                else:
                    basis[p] = v
                    need -= 1
                    break
            if need == 0:
                qcl = max(qcl, S[g][lam[g]])
                break
    return hD, crD, heta, qcl


g = '1101000'
E = ['000011', '000101', '011000', '101001']
TABLE = [
    # name, rows, expected (h_D, cr D, h_eta, Q_Cl)
    ('repetition [3,1,3]', ['111'], (2, 1, 3, 3)),
    ('repetition [4,1,4]', ['1111'], (2, 1, 4, 4)),
    ('even weight [3,2,2]', ['110', '011'], (3, 1, 2, 2)),
    ('Hamming [7,4,3]', [g[-i:] + g[:-i] for i in range(4)], (4, 3, 4, 4)),
    ('simplex [7,3,4]', ['1110100', '0111010', '0011101'], (3, 1, 4, 4)),
    ('[3,2,2]^2 = [9,4,4]', ['110110000', '011011000', '000110110', '000011011'], (3, 2, 4, 4)),
    ('RM(1,3)', ['11111111', '01010101', '00110011', '00001111'], (4, 2, 5, 5)),
    ('C_9 = [9,5,2]', ['001100101', '010101110', '100011101', '000100001', '101101001'], (4, 3, 6, 5)),
    ('E_1 = [7,5,1]', [e + '0' for e in E] + ['0000001'], (4, 3, 5, 4)),
]
for name, rows, expected in TABLE:
    got = invariants(rows)
    assert got == expected, (name, got, expected)
    hD, crD, heta, qcl = got
    print('%-22s hD=%d crD=%d h_eta=%d QCl=%d  K*_Cl=max(hD,QCl)=%d  max(hD,h_eta)=%d  PASS'
          % (name, hD, crD, heta, qcl, max(hD, qcl), max(hD, heta)))
print('Table 2 finite rows: PASS')
