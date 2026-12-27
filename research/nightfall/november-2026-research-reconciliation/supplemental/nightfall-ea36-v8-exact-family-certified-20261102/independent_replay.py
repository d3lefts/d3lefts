#!/usr/bin/env python3
"""Independent exact EA36 audit: two separate integer convolutions, prefix reconstruction,
plus cross-check of a separately compiled six-prime NTT-generated table."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from decimal import Decimal, localcontext
from math import prod
import json
P=Path(__file__).resolve().parent
raw=(P/'heights_u70.txt').read_bytes()
A=list(map(int,raw.split()));n=len(A);D=1<<70;lane=21
assert n==65536 and all(0<=v<=D for v in A)
assert sum(A)==n*D//2 and n*D*D<1<<(8*lane)
pack=lambda v:int.from_bytes(b''.join(int(q).to_bytes(lane,'little') for q in v),'little')
conv=lambda u,v:(pack(u)*pack(v)).to_bytes((2*n-1)*lane,'little')
# Checker 1: directly multiply rational height profile against its complement.
Craw=conv(A,[D-v for v in A[::-1]])
C=[int.from_bytes(Craw[i*lane:(i+1)*lane],'little') for i in range(2*n-1)]
M=max(C);max_lags=[j-(n-1) for j,z in enumerate(C) if z==M]
# Checker 2: independent bilateral autocorrelation/prefix sum identity.
Rraw=conv(A,A[::-1]);pr=[0]
for v in A:pr.append(pr[-1]+v)
for k in range(n):
 Rk=int.from_bytes(Rraw[(n-1+k)*lane:(n+k)*lane],'little')
 Cp=D*(pr[n]-pr[k])-Rk
 Cn=D*pr[n-k]-Rk
 assert C[n-1+k]==Cp,(k,'positive')
 assert C[n-1-k]==Cn,(k,'negative')
# Checker 3: 6 independent C++ NTT moduli, and CRT dominance.
fields=[(998244353,3),(1004535809,3),(469762049,3),(167772161,3),(754974721,11),(1224736769,3)]
assert prod(p for p,g in fields)>n*D*D
with (P/'modular_table.txt').open() as f:
 for p,g in fields:
  assert tuple(map(int,next(f).split()))==(p,g)
  row=list(map(int,next(f).split()))
  assert len(row)==2*n+1 and row[0]==0 and row[-1]==0
  assert all(z%p==c for z,c in zip(C,row[1:-1]))
 assert not f.read().strip()
score=Fraction(2*M,n*D*D)
old=Fraction(235738606580360009788056933,618970019642690137449562112)
assert score<old
with localcontext() as ctx:
 ctx.prec=70
 decimal=str(Decimal(score.numerator)/Decimal(score.denominator))
 gain_decimal=str(Decimal((old-score).numerator)/Decimal((old-score).denominator))
cert={'n':n,'denominator':'2^70','max_signed_lags':max_lags,'all_signed_grid_events':2*n+1,'numerator_max':str(M),'exact_upper_bound':str(score),'decimal':decimal,'old_v7':str(old),'strict_gain':str(old-score),'strict_gain_decimal':gain_decimal,'source_height_sha256':sha256(raw).hexdigest(),'independent_checkers':['integer_crosscorrelation','integer_autocorrelation_plus_prefix','six_prime_C++_NTT'], 'mass_exact':True,'height_constraints':True,'crt_dominates_max_coefficient':True}
(P/'certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
print('PASS',json.dumps(cert,indent=2))
