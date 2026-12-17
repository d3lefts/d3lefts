"""Convert a Kirschenman-format 59a certificate (dyadic radius) into Kawane's
c59a-agler-matrix-cube-exact-int-v1 format, generating integer congruence matrices V."""
import json, gzip, sys, math
from fractions import Fraction as F
import numpy as np
from multiprocessing import Pool

def index(K):
    I = [(a, d - a) for d in range(K + 1) for a in range(d, -1, -1)]
    sw = [I.index((b, a)) for a, b in I]
    up = [I.index((a + 1, b)) if a + b < K else -1 for a, b in I]
    deg = [a + b for a, b in I]
    return I, sw, up, deg

def build_mats(c):
    """Rebuild Kawane's scaled integer Main and cube matrices from a cert dict."""
    K, N = c["K"], c["N"]; I, sw, up, deg = index(K)
    pr, qr, S = c["r_num"], c["r_den"], 1 << c["shift_bits"]
    Z0 = [[0] * N for _ in range(N)]
    for p in range(1, N):
        for q in range(1, N):
            k1 = (p, q) if p <= q else (q, p)
            k2 = (sw[p], sw[q]) if sw[p] <= sw[q] else (sw[q], sw[p])
            k = min(k1, k2); Z0[p][q] = c["Z0_canon"][f"{k[0]},{k[1]}"]
    Zm = {}
    for m in range(3, N):
        if m <= sw[m]:
            blk = c["Zm_blocks"][str(m)]
            Zm[m] = [[0] * N] + [[0] + row for row in blk]
    for m in range(3, N):
        if m > sw[m]:
            s = Zm[sw[m]]; Zm[m] = [[s[sw[p]][sw[q]] for q in range(N)] for p in range(N)]
    def tri(u):
        M = [[0] * N for _ in range(N)]; i = 0
        for p in range(N):
            for q in range(p, N):
                M[p][q] = M[q][p] = u[i]; i += 1
        return M
    P = {m: tri(c["Pm_upper"][str(m)]) for m in range(3, N)}
    Q = {m: tri(c["Qm_upper"][str(m)]) for m in range(3, N)}
    Zs = [[Z0[p][q] * 2 * qr for q in range(N)] for p in range(N)]
    Zs[0][0] = -c["B_int"] * qr
    Zs[0][1] = Zs[1][0] = Zs[0][2] = Zs[2][0] = pr * S
    Main = [[-Zs[p][q] for q in range(N)] for p in range(N)]
    for p in range(N):
        if up[p] < 0: continue
        for q in range(N):
            if up[q] < 0: continue
            Main[p][q] += Zs[up[p]][up[q]]
    for m in range(3, N):
        for p in range(N):
            for q in range(N):
                Main[p][q] -= (P[m][p][q] + Q[m][p][q]) * 2 * qr
    cubes = {}
    for m in range(3, N):
        d = deg[m]; qp, pp = qr ** d, pr ** d; Z = Zm[m]
        C = [[0] * (2 * N) for _ in range(2 * N)]
        for p in range(N):
            for q in range(N):
                C[p][q] = 2 * P[m][p][q]; C[N + p][N + q] = 2 * Q[m][p][q]
                v = -2 * Z[p][q]
                if up[p] >= 0 and up[q] >= 0: v += 2 * Z[up[p]][up[q]]
                C[p][N + q] = C[N + q][p] = v
        for i in range(2 * N):
            C[N][i] *= qp; C[i][N] *= qp
        C[m][N] -= S * pp; C[N][m] -= S * pp
        cubes[m] = C
    return Main, cubes

def to_float_scaled(M):
    n = len(M); e = [max(0, M[i][i].bit_length() // 2) for i in range(n)]
    A = np.empty((n, n))
    for i in range(n):
        for j in range(n):
            s = e[i] + e[j]; x = M[i][j]
            A[i, j] = x / (1 << s) if s < 1000 else float(F(x, 1 << s))
    return A, e

def make_V(M, extra=62):
    n = len(M); A, e = to_float_scaled(M)
    L = np.linalg.cholesky(A)
    W = np.linalg.inv(L)
    t = max(e) + extra
    V = []
    for i in range(n):
        row = []
        for j in range(i + 1):
            m_, ex = math.frexp(float(W[i, j]))
            mi = int(m_ * (1 << 53)); tot = t - e[j] + ex - 53
            row.append(mi << tot if tot >= 0 else (mi + (1 << (-tot - 1))) >> -tot)
        V.append(row)
    return V

def check(M, V):
    """Independent exact diagonal-dominance check of V M V^T (own implementation)."""
    n = len(M)
    T = [[sum(V[i][j] * M[k][j] for j in range(i + 1)) for k in range(n)] for i in range(n)]
    diag = [0] * n; off = [0] * n
    for i in range(n):
        diag[i] = sum(V[i][j] * T[i][j] for j in range(i + 1))
        for k in range(i + 1, n):
            g = abs(sum(V[k][j] * T[i][j] for j in range(k + 1)))
            off[i] += g; off[k] += g
    worst = min(F(diag[i] - off[i], diag[i]) for i in range(n))
    return worst

def _job(arg):
    m, M = arg
    V = make_V(M)
    return m, V

def from_kir(kpath):
    d = json.load(open(kpath))
    K = d["K"]; I, sw, up, deg = index(K); N = len(I)
    R = F(d["r"]); pr, qr = R.numerator, R.denominator
    k = qr.bit_length() - 1; assert qr == 1 << k, "radius must be dyadic"
    den = d["scale"]; s48 = den.bit_length() - 1; assert den == 1 << s48
    sb = s48 + k * K; up_ = 1 << (k * K)
    B = F(d["B"]); B_int = B * (1 << sb); assert B_int.denominator == 1
    Z0 = d["Z0"]
    Z0c = {}
    for p in range(1, N):
        for q in range(p, N):
            k1 = (p, q); k2 = tuple(sorted((sw[p], sw[q]))); kk = min(k1, k2)
            Z0c[f"{kk[0]},{kk[1]}"] = Z0[kk[0]][kk[1]] * up_
    Zb = {}
    for m in range(3, N):
        if m <= sw[m]:
            z = d["Z"][m - 3]; f = pr ** deg[m] << (k * (K - deg[m]))
            Zb[str(m)] = [[z[p][q] * f for q in range(1, N)] for p in range(1, N)]
    def upper(M):
        return [M[p][q] * up_ for p in range(N) for q in range(p, N)]
    Pu = {str(m): upper(d["P"][0][m - 3]) for m in range(3, N)}
    Qu = {str(m): upper(d["Q"][0][m - 3]) for m in range(3, N)}
    c = {"format": "c59a-agler-matrix-cube-exact-int-v1", "K": K, "N": N,
         "radius": f"{pr}/{qr}", "r_num": pr, "r_den": qr, "shift_bits": sb,
         "B_int": int(B_int), "tail_N_cut": 60, "I": [list(t) for t in I],
         "Z0_canon": Z0c, "Zm_blocks": Zb, "Pm_upper": Pu, "Qm_upper": Qu}
    return c

if __name__ == "__main__":
    kpath, out = sys.argv[1], sys.argv[2]
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    c = from_kir(kpath)
    Main, cubes = build_mats(c)
    c["V_main_lower"] = make_V(Main)
    with Pool(workers) as pool:
        res = dict(pool.map(_job, list(cubes.items())))
    c["V_cubes_lower"] = {str(m): res[m] for m in cubes}
    c["congruence_shift_v"] = 62
    c["summary"] = {"source": kpath, "note": "converted from Kirschenman-format certificate; V from float64 Cholesky of Jacobi-scaled matrices"}
    with gzip.open(out, "wt") as f:
        json.dump(c, f, separators=(",", ":"))
    print("wrote", out)
