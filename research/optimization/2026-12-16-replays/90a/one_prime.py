"""Exact arithmetic for the one-prime extension of Sonny's K=13100 proof."""
from fractions import Fraction as F
from math import isqrt, prod
from pathlib import Path
import re
import hashlib
import json
import sys

p=13099
K=p+1
P=[2,3,5,7,11,13,17,19,23,29,31]
assert all(p%i for i in range(2,isqrt(p)+1))
U_num=115778792977944074655732131885914348325730263965789558017102061994904901513131
U=F(U_num,2**256)
if len(sys.argv)>1:
    src=Path(sys.argv[1])
    cert=(src/"cert_90a_ub.json").read_bytes()
    assert hashlib.sha256(cert).hexdigest()=="5d5b71771a6b115f152cc7798a1fefd3faf9951d9c733213e4e5c11049bfe707"
    rec=(src/"verify_mpfr_run.log").read_text()
    assert re.search(r"U_tot_hi\s+= [^\n]*dyadic_256 = "+str(U_num)+r" / 2\^256\)", rec)
    j=json.loads(cert)
    assert (j["P0"],j["K"],j["p0"],j["delta_scale"])==(P,K,37,10**6)
    prime_list=[n for n in range(37,p+1) if all(n%d for d in range(2,isqrt(n)+1))]
    assert prime_list[-1]==p and j["deltas_num"][len(prime_list)-1]==420361

N=1<<len(P)
W=[F(0) for _ in range(N)]
for d in range(2,K):
    e=d; t=0
    for i,q in enumerate(P):
        if e%q==0:
            t|=1<<i
            while e%q==0:e//=q
    if e==1:
        W[t]-=F(1,d)
for s in range(1,N):
    W[s]+=1/prod((F(q-1) for i,q in enumerate(P) if s>>i&1),start=F(1))
    assert W[s]>=0
Q=[F(1)]+[F(0)]*(N-1)
for B in range(1,N):
    lowbit=B&-B
    t=B^lowbit
    v=Q[t]
    s=t
    while True:
        v-=W[s|lowbit]*Q[t^s]
        if not s:break
        s=(s-1)&t
    assert v>0
    Q[B]=v
assert 1-Q[-1]==F(49926817605796270690144984886194030354008585311,307165945413269319792315843436867359866880000000)
missing=F(10**6,579639*p)
lower_margin=1-U-Q[-1]*missing
assert lower_margin>F("0.000004530588498")
print("PASS: K=13100 certificate plus one prime excludes K=13099.")
print("Strict rational margin =",lower_margin)
