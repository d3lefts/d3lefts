import sys, json; sys.path.insert(0,'.')
from explore import evaluate
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
x0 = np.array([19/150, 13/400, 1287/10000, 27/500])
cache = {}
def ev(x):
    key = tuple(np.round(x, 15))
    if key not in cache:
        p = dict(a=str(Fr(x[0]).limit_denominator(10**14)), b0=str(Fr(x[1]).limit_denominator(10**14)),
                 c0=str(Fr(x[2]).limit_denominator(10**14)), tan_half_delta=str(Fr(x[3]).limit_denominator(10**14)))
        cache[key] = evaluate(p, 40)
    return cache[key]
N = len(ev(x0)[1])
SC = 1e4
def f(x):
    r = ev(x)
    return 1e3 if r is None else (r[0]-0.844)*SC
def cons(x):
    r = ev(x)
    return -np.ones(N) if r is None else np.array(r[1]) - 1e-9
if __name__ == "__main__":
  res = minimize(f, x0, method='SLSQP', constraints=[{'type':'ineq','fun':cons}],
               options=dict(maxiter=200, ftol=1e-14, eps=1e-7), )
  print(res.message, res.nit)
  x = res.x; r = ev(x)
  print(list(x), r[0], 0.84408618768656634 - r[0], min(r[1]))
  m = np.array(r[1]); print(np.argsort(m)[:6], np.sort(m)[:6])
  json.dump(list(x), open('opt_x.json','w'))
