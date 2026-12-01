# Exact check of the slice access coupling.
# Y ~ mu_p on {0,1}^n (p = w/n). If |Y| = v > w, flip a uniformly random (v-w)-subset of Y's ones;
# if v < w, flip a uniformly random (w-v)-subset of Y's zeros. X is the result.
# Checks: (1) X is uniform on the weight-w slice; (2) eta_i(y) = Pr(X_i != Y_i | Y=y) obeys
# max_i eta_i(y) <= |v-w| / (a n), a = min(p, 1-p); (3) E max_i eta_i(Y) <= sqrt(p(1-p) n) / (a n).
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, sqrt
def run(n, w):
    p = F(w, n); a = min(p, 1 - p)
    law = {}; emax = F(0)
    for y in product((0, 1), repeat=n):
        v = sum(y); py = p**v * (1 - p)**(n - v)
        ones = [i for i in range(n) if y[i]]; zeros = [i for i in range(n) if not y[i]]
        pool, k = (ones, v - w) if v >= w else (zeros, w - v)
        subs = list(combinations(pool, k)); ps = F(1, len(subs))
        for S in subs:
            x = list(y)
            for i in S: x[i] ^= 1
            law[tuple(x)] = law.get(tuple(x), 0) + py * ps
        eta = F(k, len(pool)) if k else F(0)
        assert eta <= F(abs(v - w)) / (a * n), (n, w, y)
        emax += py * eta
    slice_pts = [x for x in product((0, 1), repeat=n) if sum(x) == w]
    assert set(law) == set(slice_pts) and all(law[x] == F(1, comb(n, w)) for x in slice_pts)
    bound = sqrt(float(p * (1 - p)) * n) / (float(a) * n)
    assert float(emax) <= bound + 1e-12
    return float(emax), bound
for n in range(2, 13):
    for w in range(1, n):
        e, b = run(n, w)
    print(f"n={n:2d}: all w ok; e.g. w={n//2}: E max eta = {run(n, n//2)[0]:.4f} <= {run(n, n//2)[1]:.4f}")
