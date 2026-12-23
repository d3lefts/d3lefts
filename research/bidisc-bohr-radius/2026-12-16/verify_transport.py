#!/usr/bin/env python3
"""Zero-float replay for the 59a scalar transport and rank-one retarget."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from math import isqrt, lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT / 'upstream' / 'k12_7471_24671_cert.json.gz'
PIN = '762fbc59b3cc63967b1ce7e348627f3997d77458'
HASH = '7f6c82bb953d0785fe70f20e92a9bba7a4d8c189c080d792f5b19a7bb6e2b060'
CHECKER_HASH = '1bf2aaf82b22736a3ebe06a5ca1b707a584ad8a291274d9c27f7c04e21a86a19'
A = Fraction(7471,24671)
OLD_B = Fraction(4398037743839,2**42)
B = Fraction('0.9999980047')
R = Fraction('0.302825198405')

def digest(path):
    with path.open('rb') as f:
        return __import__('hashlib').file_digest(f,sha256).hexdigest()

def check(condition, message):
    if not condition: raise ValueError(message)

def det_bareiss(a):
    a = [row[:] for row in a]
    prev=1
    for k in range(len(a)-1):
        pivot=a[k][k]
        if pivot==0:
            raise ArithmeticError('zero leading pivot')
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                x,rem=divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev)
                check(rem==0,'nonintegral Bareiss step')
                a[i][j]=x
            a[i][k]=0
        prev=pivot
    return a[-1][-1]

def det_main(c, B, flint):
    """Construct the symmetric integer Main matrix at the old radius, new B."""
    n=c['N']; S=2**c['shift_bits']; ids=list(map(tuple,c['I']))
    iso={ab:i for i,ab in enumerate(ids)}
    sw=[iso[b,a] for a,b in ids]; sh=[iso.get((a+1,b),n) for a,b in ids]
    d=lcm(S,2*A.denominator,2*B.denominator)
    Z=[[0]*(n+1) for _ in range(n+1)]
    Z[0][0]=int(-B*d/2)
    for p in (1,2): Z[0][p]=Z[p][0]=int(A*d/2)
    for p in range(1,n):
        for q in range(1,n):
            k=min(tuple(sorted((p,q))),tuple(sorted((sw[p],sw[q]))))
            Z[p][q]=c['Z0_canon'][f'{k[0]},{k[1]}']*(d//S)
    M=[[Z[sh[p]][sh[q]]-Z[p][q] for q in range(n)] for p in range(n)]
    sums=[0]*(n*(n+1)//2)
    for kind in ('Pm_upper','Qm_upper'):
        for m in range(3,n):
            for j,v in enumerate(c[kind][str(m)]): sums[j]+=v
    i=0
    for p in range(n):
        for q in range(p,n):
            M[p][q]-=sums[i]*(d//S)
            M[q][p]=M[p][q]
            i+=1
    det=det_bareiss(M)
    if flint:
        from flint import fmpz_mat
        check(fmpz_mat(M).det()==det,'FLINT disagrees with integer Bareiss')
        print('Independent FLINT determinant: exact match',flush=True)
    return det

def budget(s, B, digits=35, end=80, alt=False):
    check(A<s<1,'new radius must lie strictly between old radius and one')
    D=10**digits
    def upper(n):
        v=isqrt(n*D*D)+1
        check(v*v>=n*D*D,'invalid sqrt cap')
        return Fraction(2*v,D)
    if alt:
        # Independent sum layout and elementary bound for the far tail.
        t=s*B/A
        pow_s=s; pow_a=Fraction(1)
        for n in range(2,end+1):
            pow_s*=s; pow_a*=A
            t+=upper(n)*(pow_s-s*pow_a if n<=12 else pow_s)
        # sqrt(n) <= n, and closed-form arithmetico-geometric sum
        return t+2*s**(end+1)*((end+1)/(1-s)+s/(1-s)**2)
    first=sum(upper(n)*(s**n-(s/A)*A**n) for n in range(2,13))
    tail=sum(upper(n)*s**n for n in range(13,end+1))
    return s*B/A+first+tail+2*s**(end+1)*(end+1-end*s)/(1-s)**2

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--cert',type=Path,default=ORIGINAL)
    p.add_argument('--workers',type=int,default=4)
    p.add_argument('--negative', choices=('radius','matrix'))
    p.add_argument('--flint', action='store_true')
    v=p.parse_args()
    upstream=ROOT/'upstream'/'verify_c59a_k12.py'
    check(digest(v.cert)==HASH,'source certificate SHA-256 mismatch')
    check(digest(upstream)==CHECKER_HASH,'source verifier SHA-256 mismatch')
    sys.path.insert(0,str(upstream.parent))
    from verify_c59a_k12 import load_cert, verify_certificate_dict
    c=load_cert(str(v.cert))
    check((c['K'],c['N'])==(12,91),'source degree or dimension mismatch')
    check(Fraction(c['r_num'],c['r_den'])==A,'source radius mismatch')
    check(Fraction(c['B_int'],2**c['shift_bits'])==OLD_B,'source budget mismatch')
    verify_certificate_dict(c,n_workers=v.workers,verbose=True)
    target_B=Fraction('0.99999800468') if v.negative=='matrix' else B
    check(0<target_B<OLD_B,'rank-one check needs a strict budget decrease')
    check(det_main(c,target_B,v.flint)>0,'REJECTED: new Main determinant is not positive')
    print('New Main exact determinant: positive; positive definite by rank-one downdate',flush=True)
    s=Fraction('0.302825198407') if v.negative=='radius' else R
    result=budget(s,B)
    check(result==budget(s,B,alt=True),'transport routes disagree')
    slack=1-result
    with localcontext() as ctx:
        ctx.prec=30
        print('Transport slack:',Decimal(slack.numerator)/Decimal(slack.denominator))
    check(slack>0,'REJECTED: larger claimed radius fails transport budget')
    print('PASS exact lower bound:',s)

if __name__=='__main__': main()
