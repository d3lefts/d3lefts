#!/usr/bin/env python3
"""Exact spin-0 square subtraction from Xiang's pinned spin-5 test function.

No floating-point arithmetic, third-party dependencies, or network access.
"""
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path

DIR = Path(__file__).resolve().parent
FILES = {
    "dod_s28_s5_cert.json": "56965820714582409a59c0998ab0f797e21e5230a8e3f9fcbf16d58ae3302fa6",
    "dod_s28_s5_cert.h": "51fe42fa82905f114c5a220ea6518f51b59848ce40e4cdb3506cca6e3335559e",
    "verify_exact_dod_s28_s5.py": "7ceb16177cb2ab9afea6911ac03a437c8ce84022136b0d6251cbd72d3101b401",
}
N = 10**12
Q_NUM = [N, -311994982287, -53254561161, 7058107246, 962332040, -59610952]
B_NUM = [5931074976646, -1918594627313, 573230846106, 35335774260, -364784069,
         152484929, -2296906470021, 79465528639, -49187335173, 3547164929,
         -618242283, 41520099663, 7308556081, -194590246, 50679736, 594360218,
         -31521415, -1634855, 3767682, -66249, 3553]
DELTA = F(3, 2000000)

def require(ok, context):
    if not ok:
        raise ValueError(context)

def moment(j):
    """E|U|^(2j) in dimension 3, U coordinates N(0, 1/2)."""
    a = F(1)
    for i in range(j):
        a *= F(2*i + 3, 2)
    return a

def product_polynomial(a, b):
    """E[(s+|U|²+2 sqrt(s) U1)^a (s+|U|²−2 sqrt(s) U1)^b]."""
    p = [F(0)] * 11
    for i in range(a+1):
        for j in range(b+1):
            h = i+j
            if h % 2:
                continue
            m = h//2
            n = a+b-h
            c = F(comb(a, i)*comb(b, j)*2**h*(-1)**j, 2*m+1)
            # E[U1^(2m) |U|^(2k)] = E[cos^(2m)θ] E[|U|^(2k+2m)]
            for k in range(n+1):
                p[m+n-k] += c * comb(n, k) * moment(k+m)
    require(p[a+b] == 1 and not any(p[a+b+1:]), "radial degree")
    return p

def make_direction():
    q = [F(x, N) for x in Q_NUM]
    p = [F(0)] * 11
    for i in range(6):
        for j in range(6):
            p[i+j] += q[i] * q[j]
    pairs = [(i,j) for i in range(6) for j in range(i,6)]
    P = {(i,j):product_polynomial(i,j) for i,j in pairs}
    B = [[F(0)]*9 for _ in range(9)]
    for (i,j),x in zip(pairs, B_NUM):
        B[i][j] = B[j][i] = F(x,N)
    def poly(k):
        return sum((1+(i!=j))*B[i][j]*P[i,j][k] for i,j in pairs)
    for d in range(10,-1,-1):
        i,j = max(0,d-5), min(d,5)
        B[i][j] += (p[d]-poly(d))/(1+(i!=j))
        B[j][i] = B[i][j]
    require([poly(k) for k in range(11)] == p, "exact square identity mismatch")
    mass = sum(p[k] * moment(k) for k in range(11))
    require(mass == sum(B[i][j]*2**(i+j)*moment(i)*moment(j)
                        for i in range(6) for j in range(6)),
            "two independent expressions for integral disagree")
    return B,mass

def ldlt(M):
    n = len(M)
    L = [[F(i==j) for j in range(n)] for i in range(n)]
    D = [F(0)]*n
    for i in range(n):
        for j in range(i):
            L[i][j]=(M[i][j]-sum(L[i][k]*L[j][k]*D[k] for k in range(j)))/D[j]
        D[i]=M[i][i]-sum(L[i][k]**2*D[k] for k in range(i))
        require(D[i] > 0, f"strict positive definiteness fails at pivot {i}")
    require(all(M[i][j]==sum(L[i][k]*L[j][k]*D[k] for k in range(n))
                for i in range(n) for j in range(n)), "LDLt reconstruction")
    return D

def check():
    for f,sha in FILES.items():
        require(sha256((DIR/"upstream"/f).read_bytes()).hexdigest()==sha, "upstream pin: "+f)
    J=json.loads((DIR/"upstream"/"dod_s28_s5_cert.json").read_bytes())
    require(J["S0_sp"][:6]==[[i,0] for i in range(6)], "basis")
    den=J["DEN"]
    W=[[F(x, den) for x in row] for row in J["W0_int"]]
    B,mass=make_direction()
    def corrected(d):
        return [[W[i][j]-d*B[i][j] for j in range(9)] for i in range(9)]
    ldlt(corrected(DELTA))
    ldlt([[F(x,den) for x in row] for row in J["W1_int"]])
    ldlt([[F(x,den) for x in row] for row in J["W5_int"]])
    try:
        ldlt(corrected(2*DELTA))
    except ValueError:
        pass
    else:
        raise ValueError("negative control accepted 2× subtraction")
    x,y=F(J["f0_num_Q"]),F(J["lam_den_Q"])
    eps,sa,V,P=(F(J[k]) for k in ["eps_cert","sa","V_hi_Q","pi32_lo_Q"])
    factor=(1+eps)**3*V*sa**3/P
    old=factor*x/y
    require(old==F(J["eff_hi_Q"]), "baseline ratio")
    require(x>DELTA and y>DELTA*mass and x*mass<y,"positive and improving")
    new=factor*(x-DELTA)/(y-DELTA*mass)
    scale=10**12
    displayed=(new.numerator*scale+new.denominator-1)//new.denominator
    require(F(displayed-1,scale)<new<=F(displayed,scale), "upward rounding")
    def fmt(m):
        return f"{m//scale}.{m%scale:012d}"
    print("PASS: q(s)^2 direction, exact normalized mass, 28 LDL pivots; 2× fails")
    print("Old effective endpoint =",old)
    print("New effective endpoint =",new)
    print("C_102c <=",fmt(displayed))
    v=(old-new)*scale
    print("Gain over previous exact endpoint >",fmt((v.numerator-1)//v.denominator))

if __name__ == "__main__":
    check()
