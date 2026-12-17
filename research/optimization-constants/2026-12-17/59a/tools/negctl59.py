"""Negative controls for a Kirschenman-format 59a certificate: each tampered copy must be REJECTED
by verify_stdlib.py. Usage: python3 negctl59.py CERT.json VERIFY_STDLIB.py [jobs]"""
import json, sys, subprocess, tempfile, os, copy
from fractions import Fraction as F
cert, ver = sys.argv[1], sys.argv[2]; jobs = sys.argv[3] if len(sys.argv) > 3 else "3"
d0 = json.load(open(cert))
def bump_r(d):   # radius 2e-8 above the claim, same matrices
    d["r"] = str(F(d["r"]) + F(1, 50000000))
def bump_r_tail(d):  # radius just past the degree-K extremal ceiling
    d["r"] = str(F(302825280, 10**9))
def lower_B(d):  # claim a budget 1e-7 smaller than certified
    d["B"] = str(F(d["B"]) - F(1, 10**7))
def idx(K):
    I = [(a, k - a) for k in range(K + 1) for a in range(k, -1, -1)]
    return [I.index((b, a)) for a, b in I]
def flip_cube(d):  # perturb one Z entry of one cube and its swap partner consistently
    sw = idx(d["K"]); m, p, q = 10, 5, 7
    d["Z"][m - 3][p][q] += 1 << 34
    if (sw[m], sw[p], sw[q]) != (m, p, q): d["Z"][sw[m] - 3][sw[p]][sw[q]] += 1 << 34
def drop_main_shift(d):  # raise one top-degree Z0 diagonal entry (and its swap partner) by 2^-8
    sw = idx(d["K"]); i = len(d["Z0"]) - 1
    for j in {i, sw[i]}: d["Z0"][j][j] += 1 << 40
ctl = [("radius +2e-8", bump_r), ("radius 0.302825280", bump_r_tail), ("B - 1e-7", lower_B),
       ("one cube Z entry +2^-18", flip_cube), ("one Z0 diagonal +2^-8", drop_main_shift)]
ok = True
for name, f in ctl:
    d = copy.deepcopy(d0); f(d)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as t:
        json.dump(d, t, separators=(",", ":")); p = t.name
    r = subprocess.run([sys.executable, "-I", ver, p, "--jobs", jobs], capture_output=True, text=True)
    os.unlink(p)
    rej = r.returncode != 0 and "PASS" not in r.stdout
    msg = (r.stderr.strip().splitlines() or [""])[-1][:120]
    print(f"{'REJECTED' if rej else 'ACCEPTED (BAD)'}: {name}: {msg}")
    ok &= rej
print("ALL NEGATIVE CONTROLS REJECTED" if ok else "SOME CONTROL WAS ACCEPTED")
sys.exit(0 if ok else 1)
