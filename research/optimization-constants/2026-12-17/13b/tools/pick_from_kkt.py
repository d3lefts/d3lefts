"""How params.json was chosen (not needed for the replay). Needs mpmath and the discovery/ folder and
data/soc.json of 13b-local-min.zip (set ROOT below). Takes the certified KKT point x* of Gu's family, steps
5e-13 into the valid region so each of the three tight conditions is about 5e-13, rounds to 16 digits."""
ROOT = '../13b-local-min'
import json, sys
sys.path.insert(0, ROOT + '/discovery')
from kkt import grads, F, ACT
from m13b import evaluate
from mpmath import mp, mpf, matrix, lu_solve, nstr
from fractions import Fraction as Fr
mp.dps = 80
soc = json.load(open(ROOT + '/data/soc.json')); xs = [mpf(v) for v in soc['x']]; z = [mpf(v) for v in soc['z']]
base, G = grads(xs); G = G[1:]
d = lu_solve(matrix([G[0], G[1], G[2], z]), matrix([1, 1, 1, 0]))
t = mpf('5e-13')
x = [xs[i] + t*d[i] for i in range(4)]
DEN = 10**16
q = [Fr(int(mp.nint(v*DEN)), DEN) for v in x]
xq = [mpf(v.numerator)/v.denominator for v in q]
o = evaluate(xq); md = dict(o['margins'])
print("params", [str(v) for v in q])
print("area", nstr(o['area'], 25), "area - A*", nstr(o['area'] - mpf(soc['A']), 5))
print("active", [nstr(md[n], 5) for n in ACT])
print("min other margin", min((v, n) for n, v in md.items() if n not in ACT))
json.dump(dict(a=str(q[0]), b0=str(q[1]), c0=str(q[2]), tan_half_delta=str(q[3])), open('params_candidate.json', 'w'), indent=1)
