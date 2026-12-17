"""Exact front end for chk86 (independent second checker, written for this project).
Reads a C86 certificate (edges, node_densities, A, b, bound), checks the exact conditions, and writes the
data the C/FLINT positivity and integral checker needs.   python3 -I prep.py cert.json out.txt"""
import json, sys
from fractions import Fraction as F
from math import gcd
from flint import fmpz_poly

c = json.load(open(sys.argv[1]))
e = [F(x) for x in c['edges']]; h = [F(x) for x in c['node_densities']]
A = [[int(t) for t in Q] for Q in c['A']]; B = [F(x) for x in c['b']]
n = len(e)
ok = True
def need(cond, msg):
    global ok
    if not cond: print('FAIL:', msg); ok = False
need(e[0] > 0, 'first edge positive')
need(all(e[i + 1] > e[i] for i in range(n - 1)), 'edges increasing')
need(all(x >= 0 for x in h) and h[0] == 0 and h[-1] == 0, 'densities nonnegative, zero at ends')
need(len(A) == len(B) and all(x >= 0 for x in B), 'weights nonnegative')
need(len({tuple(Q) for Q in A}) == len(A), 'polynomials distinct')
for Q in A:
    g = 0
    for t in Q: g = gcd(g, t)
    P = fmpz_poly(Q)
    need(P.degree() >= 1 and Q[-1] > 0 and g == 1, f'primitive, positive leading coefficient {Q[:3]}')
    fac = P.factor()[1]
    need(len(fac) == 1 and fac[0][1] == 1, f'irreducible {Q[:3]}')
# mass and first moment of the piecewise-linear density, cell by cell
m = T = F(0)
for i in range(n - 1):
    a, b, ha, hb = e[i], e[i + 1], h[i], h[i + 1]
    m += (b - a) * (ha + hb) / 2
    T += (b - a) * (ha * (2 * a + b) + hb * (a + 2 * b)) / 6
bound = T / m
need(bound == F(c['bound']), 'declared bound equals T/m')
degsum = sum(bj * (len(Q) - 1) for Q, bj in zip(A, B))
need(degsum < m, 'degree condition')
# slope jumps: density'' = sum_k J_k delta_{e_k}
s = [F(0)] + [(h[i + 1] - h[i]) / (e[i + 1] - e[i]) for i in range(n - 1)] + [F(0)]
J = [s[i + 1] - s[i] for i in range(n)]
need(sum(J) == 0 and sum(j * x for j, x in zip(J, e)) == 0, 'jump identities')
need(sum(j * x * x for j, x in zip(J, e)) / 2 == m, 'mass from jumps')
cells = [(e[i], e[i + 1]) for i in range(n - 1) if h[i] > 0 or h[i + 1] > 0]
P = [(Q, bj) for Q, bj in zip(A, B) if bj > 0]
with open(sys.argv[2], 'w') as o:
    K = [(x, j) for x, j in zip(e, J) if j != 0]
    o.write(f'{len(K)}\n')
    for x, j in K: o.write(f'{x.numerator} {x.denominator} {j.numerator} {j.denominator}\n')
    o.write(f'{m.numerator} {m.denominator}\n{len(P)}\n')
    for Q, bj in P: o.write(f'{len(Q) - 1} ' + ' '.join(map(str, Q)) + f' {bj.numerator} {bj.denominator}\n')
    o.write(f'{len(cells)}\n')
    for a, b in cells: o.write(f'{a.numerator} {a.denominator} {b.numerator} {b.denominator}\n')
print(f'exact part: {"OK" if ok else "FAILED"}; bound T/m = {bound} = {float(bound):.15f}; '
      f'sum b deg / m = {float(degsum / m):.10f}; {len(cells)} support cells; {len(P)} weighted auxiliaries')
sys.exit(0 if ok else 1)
