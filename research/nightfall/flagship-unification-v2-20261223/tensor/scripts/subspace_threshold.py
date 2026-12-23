#!/usr/bin/env python3
"""Edit filtration of a linear subspace W under a linear code, over Q.
J_r(W) = Phi^* I(E^{r-1}(Phi(W))), E^{s}(X) = union over |S|=s of cylinders.
Compares J_r with I(W)^r (= symbolic power, char 0) and with the relative
distance d_rel = min wt(Phi(x)), x not in W."""
import itertools, subprocess, sys, json, random, tempfile, os
import sympy as sp

def rowspace_ann(M):
    """rows of M span a subspace U of Q^m; return basis of annihilator (equations)."""
    M = sp.Matrix(M)
    if M.rows == 0:
        return [list(r) for r in sp.eye(M.cols).tolist()]
    ns = M.nullspace()
    return [list(v.T) for v in ns]

def rel_distance(G, Wbasis):
    """G: k x n, columns = coordinate forms; W subspace of Q^k (basis vectors as rows)."""
    k, n = len(G), len(G[0])
    Gm = sp.Matrix(G)
    Wm = sp.Matrix(Wbasis) if Wbasis else sp.zeros(0, k)
    best = None
    for T in range(n, -1, -1):
        for Tset in itertools.combinations(range(n), T):
            # ker l_T = {x : x^T G[:,Tset] = 0}
            if T:
                K = Gm[:, list(Tset)].T.nullspace()
            else:
                K = [sp.eye(k)[:, i] for i in range(k)]
            # is ker l_T contained in W?
            if not K:
                continue
            Km = sp.Matrix.hstack(*K).T
            stack = sp.Matrix.vstack(Wm, Km) if Wm.rows else Km
            if stack.rank() > Wm.rank():
                return n - T
    return None  # W = whole space

def singular_test(G, Wbasis, rmax):
    k, n = len(G), len(G[0])
    Gm = sp.Matrix(G)
    Wm = sp.Matrix(Wbasis) if Wbasis else sp.zeros(0, k)
    # forms vanishing on W: V = ann(W) in (Q^k)*
    V = rowspace_ann(Wbasis) if Wbasis else [list(r) for r in sp.eye(k).tolist()]
    img = (Wm * Gm) if Wm.rows else sp.zeros(0, n)   # rows = Phi(w_i)
    lines = ["ring Ra = 0,(a(1..%d)),dp;" % k, "option(redSB);"]
    def lin(coefs, var):
        t = "+".join("(%s)*%s(%d)" % (sp.nsimplify(c), var, i+1) for i, c in enumerate(coefs) if c != 0)
        return t if t else "0"
    lines.append("ideal IW = " + ",".join(lin(v, "a") for v in V) + ";")
    lines.append("ring Rz = 0,(z(1..%d)),dp;" % n)
    lines.append("option(redSB);")
    for r in range(1, rmax+1):
        comps = []
        for S in itertools.combinations(range(n), r-1):
            Sc = [j for j in range(n) if j not in S]
            proj = img[:, Sc] if img.rows else sp.zeros(0, len(Sc))
            eqs = rowspace_ann(proj.tolist()) if proj.rows else [list(x) for x in sp.eye(len(Sc)).tolist()]
            gens = []
            for e in eqs:
                full = [0]*n
                for c, j in zip(e, Sc):
                    full[j] = c
                gens.append(lin(full, "z"))
            gens = [g for g in gens if g != "0"] or ["0"]
            nm = "C%d_%d" % (r, len(comps))
            lines.append("ideal %s = %s;" % (nm, ",".join(gens)))
            comps.append(nm)
        lines.append("ideal IZ%d = intersect(%s);" % (r, ",".join(comps)) if len(comps) > 1 else "ideal IZ%d = %s;" % (r, comps[0]))
    lines.append("setring Ra;")
    images = ",".join(lin([G[i][j] for i in range(k)], "a") for j in range(n))
    lines.append("map psi = Rz,%s;" % images)
    for r in range(1, rmax+1):
        lines.append("ideal J%d = std(psi(IZ%d));" % (r, r))
        lines.append("ideal P%d = std(IW^%d);" % (r, r))
        lines.append('print("R %d " + string(size(reduce(P%d,J%d))==0) + " " + string(size(reduce(J%d,P%d))==0));' % (r, r, r, r, r))
    lines.append("quit;")
    with tempfile.NamedTemporaryFile("w", suffix=".sing", delete=False) as f:
        f.write("\n".join(lines)); fn = f.name
    out = subprocess.run(["Singular", "-q", fn], capture_output=True, text=True, timeout=600).stdout
    os.unlink(fn)
    res = {}
    for ln in out.splitlines():
        if ln.startswith("R "):
            _, r, p_in_j, j_in_p = ln.split()
            res[int(r)] = (p_in_j == "1", j_in_p == "1")
    return res, out

if __name__ == "__main__":
    G = json.loads(sys.argv[1]); W = json.loads(sys.argv[2]); rmax = int(sys.argv[3])
    print("d_rel", rel_distance(G, W))
    res, out = singular_test(G, W, rmax)
    print(res)
    if not res: print(out[:2000])
