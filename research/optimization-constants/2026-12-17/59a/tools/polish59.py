"""Re-optimize Z0 of a Kirschenman-format 59a certificate with P,Q,Z fixed (one N x N SDP),
then round to the 2^-48 grid with an exact-safe diagonal repair. Writes a new JSON."""
import json, sys
from fractions import Fraction as Fr
import numpy as np, cvxpy as cp

src, dst = sys.argv[1], sys.argv[2]
delta = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-11
d = json.load(open(src)); K = d["K"]; den = d["scale"]
if len(sys.argv) > 4:  # evaluate at a smaller radius: cubes stay PSD since [[P,tA],[tA^T,Q]] = t*cube + (1-t)*diag(P,Q)
    assert Fr(sys.argv[4]) <= Fr(d["r"]); d["r"] = str(Fr(sys.argv[4]))
R = Fr(d["r"]); r = float(R)
I = [(a, k - a) for k in range(K + 1) for a in range(k, -1, -1)]; N = len(I)
sw = [I.index((b, a)) for a, b in I]
up = [I.index((a + 1, b)) if a + b < K else -1 for a, b in I]
deg = np.array([a + b for a, b in I])
Cint = np.zeros((N, N), dtype=object)
for m in range(3, N):
    Cint += np.array(d["P"][0][m - 3], dtype=object) + np.array(d["Q"][0][m - 3], dtype=object)
C = np.array([[float(Fr(int(x), den)) for x in row] for row in Cint])
S = np.zeros((N, N))
for q in range(N):
    if up[q] >= 0: S[up[q], q] = 1
Pi = np.zeros((N, N)); Pi[np.arange(N), sw] = 1
w = 1.6 ** (deg / 2.0); W = np.diag(w)
Z = cp.Variable((N, N), symmetric=True)
B = cp.Variable()
cons = [Pi @ Z @ Pi.T == Z, Z[0, 0] == -B / 2, Z[0, 1] == r / 2, Z[0, 2] == r / 2]
cons += [Z[0, j] == 0 for j in range(3, N)]
Main = S.T @ Z @ S - Z - C
Ms = W @ Main @ W
cons.append((Ms + Ms.T) / 2 >> delta * np.eye(N))
prob = cp.Problem(cp.Minimize(B), cons)
prob.solve(solver="CLARABEL", tol_gap_abs=1e-13, tol_gap_rel=1e-13, tol_feas=1e-13, max_iter=400, verbose=False)
print("status", prob.status, "B_opt", B.value, "old B", float(Fr(d["B"])))
z = Z.value
z = (z + z.T) / 2; z = (z + Pi @ z @ Pi.T) / 2
enc = np.rint(den * z).astype(object)
enc[0, :] = 0; enc[:, 0] = 0
# exact-ish float check of main with rounded Z0 and the fixed row/col 0, then diag repair
zr = np.array([[float(Fr(int(x), den)) for x in row] for row in enc])
zr[0, 0] = z[0, 0]; zr[0, 1] = zr[1, 0] = zr[0, 2] = zr[2, 0] = r / 2
mainr = S.T @ zr @ S - zr - C
lam = np.linalg.eigvalsh(W @ mainr @ W)[0] / w.max() ** 2
lam_raw = np.linalg.eigvalsh(mainr)[0]
tau = max(0.0, -min(lam_raw, 0)) + 2e-12
rep = np.rint(den * tau * (K + 1 - deg)).astype(np.int64)
for i in range(1, N): enc[i, i] -= int(rep[i])
Bnew = Fr(int(np.ceil(den * (-2 * z[0, 0]) + 2 * den * tau * (K + 1))) + 1, den)
d["Z0"] = [[int(x) for x in row] for row in enc]
d["B"] = str(Bnew)
tail = sum(2 * n ** 0.5 * r ** n for n in range(K + 1, 120))
print("lam_raw", lam_raw, "tau", tau, "B", float(Bnew), "total", float(Bnew) + tail, "slack", 1 - float(Bnew) - tail)
json.dump(d, open(dst, "w"), separators=(",", ":"))
