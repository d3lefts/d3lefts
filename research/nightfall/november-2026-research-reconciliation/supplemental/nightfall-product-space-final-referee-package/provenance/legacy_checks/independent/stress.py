"""Independent floating-point stress tests of the NIGHTFALL product-space lemmas.
Written from the manuscript statements only (no code reused from the evidence bundle).
Finite tests are not proofs; they look for counterexamples.
"""
import itertools, math, random, json, sys
import numpy as np
from scipy.optimize import linprog

H = (8/5)**1.5; RHO = 4-2*math.sqrt(3)
CPROD = H*math.sqrt(15)/(125*RHO*math.pi**4)
TOL = 1e-9
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261110)

def random_law(sizes, extreme):
    law = []
    for q in sizes:
        if extreme:
            w = [10**rng.uniform(-4, 0) for _ in range(q)]
        else:
            w = [rng.uniform(0.05, 1) for _ in range(q)]
        s = sum(w); law.append([x/s for x in w])
    return law

def points(sizes): return list(itertools.product(*[range(q) for q in sizes]))

def mass(law, x): return math.prod(law[i][x[i]] for i in range(len(x)))

def degree(sizes, vals):
    """Interaction degree via ANOVA under the uniform law (degree is law-independent on full support)."""
    pts = points(sizes); n = len(sizes)
    f = np.array(vals, float).reshape(sizes)
    deg = 0
    for r in range(n, 0, -1):
        for S in itertools.combinations(range(n), r):
            # f_S = sum_{T subset S} (-1)^{|S|-|T|} E[f | x_T]
            comp = np.zeros_like(f)
            for t in range(len(S)+1):
                for T in itertools.combinations(S, t):
                    axes = tuple(i for i in range(n) if i not in T)
                    m = f.mean(axis=axes, keepdims=True) if axes else f
                    comp = comp + (-1)**(len(S)-t)*np.broadcast_to(m, f.shape)
            if np.abs(comp).max() > 1e-9:
                return r
    return 0

def lowdeg_real(sizes, d):
    n = len(sizes); f = np.zeros(sizes)
    for r in range(1, d+1):
        for S in itertools.combinations(range(n), r):
            shape = [sizes[i] if i in S else 1 for i in range(n)]
            f = f + np.random.default_rng(rng.randrange(1 << 30)).normal(size=shape)
    f = f - (f.max()+f.min())/2; f = f/np.abs(f).max()
    return [float(f[x]) for x in points(sizes)]

def cert_rows(sizes, vals):
    pts = points(sizes); n = len(sizes); rows = []
    for k, x in enumerate(pts):
        A = []; b = []
        for j, y in enumerate(pts):
            if j == k: continue
            A.append([-1.0 if x[i] != y[i] else 0.0 for i in range(n)]); b.append(-abs(vals[k]-vals[j]))
        res = linprog(np.ones(n), A_ub=A, b_ub=b, bounds=[(0, None)]*n, method='highs')
        assert res.status == 0
        rows.append(np.maximum(res.x, 0))
    return rows

def influences(sizes, law, vals):
    pts = points(sizes); idx = {x: k for k, x in enumerate(pts)}; n = len(sizes)
    I = []; L = []; directed = []
    for i in range(n):
        sq = ab = dr = 0.0
        for k, x in enumerate(pts):
            for s in range(sizes[i]):
                y = list(x); y[i] = s; dlt = vals[k]-vals[idx[tuple(y)]]
                m = mass(law, x)*law[i][s]
                sq += m*dlt*dlt; ab += m*abs(dlt); dr += m*max(0, dlt)
        I.append(sq/2); L.append(2*ab); directed.append(dr)
    mu = [mass(law, x) for x in pts]
    mean = sum(m*v for m, v in zip(mu, vals)); V = sum(m*(v-mean)**2 for m, v in zip(mu, vals))
    return I, L, directed, V, mu

def check(sizes, law, vals, d, boolean):
    pts = points(sizes); n = len(sizes)
    rows = cert_rows(sizes, vals); K = max(r.sum() for r in rows)
    I, L, directed, V, mu = influences(sizes, law, vals)
    out = {}
    # Lemma B (and range-sensitive B2)
    out['lemmaB'] = K <= (math.pi**2*d*d/(4 if boolean else 2)) + TOL
    if V < 1e-14: return out, K
    # Lemma A (eq. 5) or eq. 7, random weights
    for _ in range(3):
        w = [10**rng.uniform(-2, 2) for _ in range(n)]
        lhs = 0.0
        for a, x in enumerate(pts):
            for b, y in enumerate(pts):
                if boolean:
                    if not (vals[a] == 1 and vals[b] == 0): continue
                    num = 1.0
                else:
                    num = max(0.0, vals[a]-vals[b])**3
                    if num == 0: continue
                s = sum(w[i]*rows[a][i]*rows[b][i] for i in range(n) if x[i] != y[i])
                if s <= 0: out['positivity'] = False; continue
                lhs += mu[a]*mu[b]*num/s
        rhs = sum(directed[i]/w[i] for i in range(n)) if boolean else 1.5*sum(L[i]/w[i] for i in range(n))
        out.setdefault('lemmaA_or_7', True)
        out['lemmaA_or_7'] &= lhs <= rhs*(1+1e-7)+1e-12
    M = max(L)
    out['lemmaC'] = H*V**1.5 <= 6*K*K*M*(1+1e-7)
    out['principle8'] = max(I) >= H*math.sqrt(15)/125*V**2.5/(sum(L)*K*K)*(1-1e-7)
    out['thm1'] = max(I) >= CPROD*V**2.5/d**6
    if boolean: out['thmB1'] = max(I) >= 16*V/(math.pi**4*d**4)*(1-1e-9)
    out['eq6'] = sum(L) <= 4*RHO*d*d+TOL
    return out, K

def lemmaD_trials(T=20000):
    worst = 0
    for _ in range(T):
        k = rng.randint(2, 5); p = np.random.default_rng(rng.randrange(1 << 30)).dirichlet(np.ones(k)*0.5)
        z = np.sort(np.array([rng.random() for _ in range(k)])); z[0] = 0; z[-1] = 1
        e = sum(p[a]*p[b]*abs(z[a]-z[b]) for a in range(k) for b in range(k))
        dz = sum(p[a]*max(z[a], 1-z[a]) for a in range(k))
        worst = max(worst, e/dz)
    return worst

if __name__ == '__main__':
    summary = {}; fails = []
    cases = 0
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
        n = rng.choice([2, 3]); sizes = [rng.choice([2, 3, 4]) for _ in range(n)]
        if math.prod(sizes) > 36: sizes = sizes[:2]
        law = random_law(sizes, extreme=trial % 2 == 0)
        pts = points(sizes)
        # Boolean case
        vals = [float(rng.random() < 0.5) for _ in pts]
        d = degree(sizes, vals)
        if d >= 1:
            res, K = check(sizes, law, vals, d, True); cases += 1
            for k_, v in res.items():
                summary.setdefault('bool_'+k_, [0, 0]); summary['bool_'+k_][0] += 1; summary['bool_'+k_][1] += (not v)
                if not v: fails.append(('bool', k_, sizes, d))
        # real low-degree case
        d = rng.randint(1, len(sizes))
        vals = lowdeg_real(sizes, d); d = degree(sizes, vals)
        res, K = check(sizes, law, vals, d, False); cases += 1
        for k_, v in res.items():
            summary.setdefault('real_'+k_, [0, 0]); summary['real_'+k_][0] += 1; summary['real_'+k_][1] += (not v)
            if not v: fails.append(('real', k_, sizes, d))
    worstD = lemmaD_trials()
    print(json.dumps({'cases': cases, 'checks[total,failed]': summary, 'failures': fails[:10],
                      'lemmaD_worst_ratio': worstD, 'rho': RHO}, indent=1))
