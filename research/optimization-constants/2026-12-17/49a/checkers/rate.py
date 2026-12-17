#!/usr/bin/env python3
"""Exact rate certificate for a state automaton (row 49a), integer arithmetic only for the claim.

Given automaton.txt, computes M, a positive integer vector v and integers P, Q with
  P * v_i <= Q * (M v)_i  for all i          (sub-eigenvector: rho(M) >= P/Q)
  v_i <= D * (M^K0 finish)_i  for all i     (start-up cover, finish = indicator of states 0,1)
  bound_num^15 * Q < P * bound_den^15       (q^15 < P/Q, so q < rho^(1/15))
and prints them (JSON) for the Lean data file. Floating point (mpmath) is only used to
*find* v; every inequality is then checked in exact integers.
Usage: python3 -I rate.py automaton.txt [digits]
"""
import sys, json
import mpmath


def read(path):
    tok = open(path).read().split(); p = 0
    n = int(tok[p]); p += 1; na = int(tok[p]); p += 1; p += 3 * na
    ne = int(tok[p]); p += 1
    M = [[0] * n for _ in range(n)]
    for _ in range(ne):
        i, a, c = int(tok[p]), int(tok[p + 1]), int(tok[p + 2]); p += 3 + c
        M[i][a] = c
    return n, M


def main():
    n, M = read(sys.argv[1])
    digits = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    mpmath.mp.dps = 60
    A = mpmath.matrix(M)
    x = mpmath.matrix([1] * n)
    for _ in range(3000):
        y = A * x + x
        s = sum(y)
        x = y / s
    rho = sum(A * x) / sum(x)
    Q = 10 ** 11
    v = [int(mpmath.floor(x[i] / x[0] * Q)) for i in range(n)]
    assert all(vi > 0 for vi in v)
    Mv = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
    P = min((Q * Mv[i]) // v[i] for i in range(n))
    assert all(P * v[i] <= Q * Mv[i] for i in range(n))
    fin = [1 if i < 2 else 0 for i in range(n)]
    K0 = 0; c = fin[:]
    while not all(ci > 0 for ci in c):
        c = [sum(M[i][j] * c[j] for j in range(n)) for i in range(n)]; K0 += 1
        assert K0 < 10
    D = max(-(-v[i] // c[i]) for i in range(n))
    assert all(v[i] <= D * c[i] for i in range(n))
    den = 10 ** digits
    # largest q = num/den with num^15 * Q < P * den^15
    lo, hi = den, 2 * den
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 15 * Q < P * den ** 15:
            lo = mid
        else:
            hi = mid
    num = lo
    assert num ** 15 * Q < P * den ** 15
    out = dict(n=n, M=M, rho=mpmath.nstr(rho, 30), rate=mpmath.nstr(rho ** (mpmath.mpf(1) / 15), 30),
               subEig=v, P_num=P, Q_den=Q, K0_init=K0, D_init=D, bound_num=num, bound_den=den,
               bound=f"{num}/{den}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()
