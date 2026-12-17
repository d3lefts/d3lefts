#!/usr/bin/env python3
"""Check the exact rate certificate for a 49a automaton with integer arithmetic only.
M is recomputed from the automaton's word lists (never read from the certificate).
Checks:  P*v_i <= Q*(Mv)_i,  0 < v_i <= D*(M^K0 finish)_i,  num^15*Q < P*den^15.
Then rho(M) >= P/Q, f(15k+2) >= count(M,finish,k+?) >= c*(P/Q)^k, so C49 >= (P/Q)^(1/15) > num/den.
Usage: python3 -I check_cert.py automaton.txt cert.json"""
import sys, json
tok = open(sys.argv[1]).read().split(); p = 0
n = int(tok[p]); p += 1; na = int(tok[p]); p += 1 + 3 * na
ne = int(tok[p]); p += 1
M = [[0] * n for _ in range(n)]
for _ in range(ne):
    i, a, c = int(tok[p]), int(tok[p+1]), int(tok[p+2]); p += 3
    words = tok[p:p+c]; p += c
    assert len(set(words)) == c
    M[i][a] += c
C = json.load(open(sys.argv[2]))
v, P, Q, K0, D = C["subEig"], C["P_num"], C["Q_den"], C["K0_init"], C["D_init"]
num, den = C["bound_num"], C["bound_den"]
assert len(v) == n and all(isinstance(x, int) and x > 0 for x in v) and P > 0 and Q > 0 and D > 0
Mv = [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
ok1 = all(P * v[i] <= Q * Mv[i] for i in range(n))
c = [1 if i < 2 else 0 for i in range(n)]
for _ in range(K0):
    c = [sum(M[i][j] * c[j] for j in range(n)) for i in range(n)]
ok2 = all(v[i] <= D * c[i] for i in range(n))
ok3 = num ** 15 * Q < P * den ** 15
print(f"perron_step {ok1}  init_cover {ok2}  rate_ineq {ok3}  bound {num}/{den}")
if ok1 and ok2 and ok3:
    print("CERT OK"); sys.exit(0)
print("CERT FAIL"); sys.exit(1)
