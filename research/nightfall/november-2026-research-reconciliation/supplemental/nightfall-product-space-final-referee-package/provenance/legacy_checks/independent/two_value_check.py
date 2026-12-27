"""Independent exact check of the R5 two-valued route on multi-symbol product laws:
bs(g) <= d^2,  D(g) <= d*bs(g),  Var(g) <= D(g)*max_i I_i(g)  (OSSS, conditional-variance form),
hence max_i I_i(g) >= Var(g)/d^3.  Exact rationals; random laws incl. extreme biases.
Written independently of the R5 scripts. Finite checks are not proofs."""
import itertools, random, sys, json
from fractions import Fraction as Q
from functools import lru_cache

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
TRIALS = int(sys.argv[2]) if len(sys.argv) > 2 else 400

def law(q, extreme):
    w = [Q(rng.choice([1, 1, 2, 3, 1000]) if extreme else rng.randint(1, 9)) for _ in range(q)]
    if extreme: w[rng.randrange(q)] = Q(1)  # create rare symbols relative to 1000s
    s = sum(w); return [x / s for x in w]

def anova_degree(sizes, g):
    n = len(sizes); pts = list(itertools.product(*map(range, sizes)))
    def cond_mean(T, x):  # uniform-law conditional mean given coords T (degree is law-independent)
        free = [i for i in range(n) if i not in T]
        tot = Q(0); cnt = 0
        for z in itertools.product(*[range(sizes[i]) for i in free]):
            y = list(x)
            for i, v in zip(free, z): y[i] = v
            tot += g[tuple(y)]; cnt += 1
        return tot / cnt
    best = 0
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            for x in pts:
                c = sum((-1) ** (len(S) - t) * cond_mean(T, x)
                        for t in range(len(S) + 1) for T in itertools.combinations(S, t))
                if c != 0: best = max(best, r); break
    return best

def run(sizes, mu, g):
    n = len(sizes); pts = list(itertools.product(*map(range, sizes)))
    m = {x: 1 for x in pts}
    for x in pts:
        p = Q(1)
        for i in range(n): p *= mu[i][x[i]]
        m[x] = p
    mean = sum(m[x] * g[x] for x in pts); V = sum(m[x] * (g[x] - mean) ** 2 for x in pts)
    I = []
    for i in range(n):
        s = Q(0)
        for x in pts:
            for a in range(sizes[i]):
                y = list(x); y[i] = a; s += m[x] * mu[i][a] * (g[x] - g[tuple(y)]) ** 2
        I.append(s / 2)
    @lru_cache(None)
    def D(partial):
        free = [i for i in range(n) if partial[i] is None]
        vals = {g[tuple(partial[i] if partial[i] is not None else z[free.index(i)] for i in range(n))]
                for z in itertools.product(*[range(sizes[i]) for i in free])}
        if len(vals) == 1: return 0
        best = None
        for i in free:
            worst = max(D(tuple(a if j == i else partial[j] for j in range(n))) for a in range(sizes[i]))
            best = 1 + worst if best is None else min(best, 1 + worst)
        return best
    depth = D(tuple([None] * n))
    bs = 0
    for x in pts:
        blocks = []
        for r in range(1, n + 1):
            for B in itertools.combinations(range(n), r):
                for z in itertools.product(*[[a for a in range(sizes[i]) if a != x[i]] for i in B]):
                    y = list(x)
                    for i, v in zip(B, z): y[i] = v
                    if g[tuple(y)] != g[x]: blocks.append(set(B)); break
        def pack(rem, used):
            best = 0
            for k, B in enumerate(rem):
                if not (B & used): best = max(best, 1 + pack(rem[k + 1:], used | B))
            return best
        bs = max(bs, pack(blocks, set()))
    return V, I, depth, bs

out = {'cases': 0, 'violations': [], 'min_ratio_maxI_d3_over_V': None, 'tight_examples': 0}
for t in range(TRIALS):
    n = rng.choice([2, 3, 3, 4]); sizes = [rng.choice([2, 3, 4]) for _ in range(n)]
    while len(sizes) > 2 and eval('*'.join(map(str, sizes))) > 48: sizes.pop()
    n = len(sizes); mu = [law(q, t % 2 == 0) for q in sizes]
    pts = list(itertools.product(*map(range, sizes)))
    mode = rng.random()
    if mode < 0.5:
        g = {x: rng.randint(0, 1) for x in pts}
    else:  # structured low-degree: threshold/parity of event indicators on a random subset
        E = [set(rng.sample(range(q), rng.randint(1, q - 1))) for q in sizes]
        S = rng.sample(range(n), rng.randint(1, n)); k = rng.randint(1, len(S))
        g = {x: int(sum(x[i] in E[i] for i in S) >= k) for x in pts}
    d = anova_degree(sizes, g)
    if d == 0: continue
    V, I, depth, bs = run(sizes, mu, g)
    out['cases'] += 1
    checks = {'bs<=d^2': bs <= d * d, 'D<=d*bs': depth <= d * bs,
              'OSSS V<=D*maxI': V <= depth * max(I), 'maxI>=V/d^3': max(I) * d ** 3 >= V}
    for k_, ok in checks.items():
        if not ok: out['violations'].append((k_, sizes, d, bs, depth))
    r = max(I) * d ** 3 / V
    out['min_ratio_maxI_d3_over_V'] = r if out['min_ratio_maxI_d3_over_V'] is None else min(out['min_ratio_maxI_d3_over_V'], r)
    out['tight_examples'] += (r == 1)
out['min_ratio_maxI_d3_over_V'] = str(out['min_ratio_maxI_d3_over_V'])
print(json.dumps(out, indent=1))
