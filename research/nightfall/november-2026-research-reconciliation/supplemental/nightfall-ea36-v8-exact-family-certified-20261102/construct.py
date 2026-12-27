#!/usr/bin/env python3
"""Rebuild NIGHTFALL v8 from v7 in exact integer arithmetic.
Five-cell zero-extended box average and alpha = 25/2^35, rounded to denominator 2^70.
"""
from pathlib import Path
from hashlib import sha256
P=Path(__file__).resolve().parent
A=list(map(int,(P/'parent_v7_heights_u37.txt').read_text().splitlines()))
n=len(A); D=1<<37; D70=1<<70;r=2;q=5;m=25;k=35
assert n==65536 and sum(A)==n*D//2 and all(0<=v<=D for v in A)
prefix=[0]
for a in A:prefix.append(prefix[-1]+a)
B=[prefix[min(n,i+r+1)]-prefix[max(0,i-r)]-q*A[i] for i in range(n)]
assert sum(B)==0
T=q*(1<<k)
# Nearest-integer rounding, with ties toward +infinity, done without floating point.
delta=[((b*m<<33)+T//2)//T for b in B]
remaining=sum(delta)
for i in range(n):
 if remaining==0:break
 if 1000<A[i]<D-1000:
  if remaining>0:delta[i]-=1;remaining-=1
  else:delta[i]+=1;remaining+=1
assert remaining==0
result=[a*(1<<33)+d for a,d in zip(A,delta)]
assert sum(result)==n*D70//2 and 0<=min(result)<=max(result)<=D70
raw=''.join(str(v)+'\n' for v in result).encode()
expected=(P/'heights_u70.txt').read_bytes()
assert raw==expected
print('EXACT_REBUILD_PASS','n',n,'sha256',sha256(raw).hexdigest(),'alpha','25/2^35')
