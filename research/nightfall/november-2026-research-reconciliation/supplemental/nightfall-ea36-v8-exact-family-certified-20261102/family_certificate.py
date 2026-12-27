#!/usr/bin/env python3
"""Exact three-lag certificate for all alpha in [0,1] along one smoothing family.
For x_alpha=(1-alpha)x + alpha*(box5*x), shows
min_{alpha in [0,1]} C(x_alpha) >= C(v7)-delta.
Proof is verified by rational endpoint/derivative comparisons only.
"""
from pathlib import Path
from fractions import Fraction
from decimal import Decimal,localcontext
import json
P=Path(__file__).resolve().parent
A=list(map(int,(P/'parent_v7_heights_u37.txt').read_text().splitlines()))
n=len(A);D=1<<37;q=5;r=2
assert n==65536 and sum(A)==n*D//2 and A[:r]==[0]*r and A[-r:]==[0]*r
prefix=[0]
for v in A:prefix.append(prefix[-1]+v)
B=[prefix[min(n,i+r+1)]-prefix[max(0,i-r)]-q*A[i] for i in range(n)]
assert sum(B)==0

def poly(k):
 if k>=0: lo=k;hi=n;other=-k
 else:lo=0;hi=n+k;other=-k
 s0=sl=sq=0
 for i in range(lo,hi):
  j=i+other; a=A[i];b=A[j];u=B[i];v=B[j]
  s0+=a*(D-b);sl+=u*(D-b)-a*v;sq+=u*v
 return (Fraction(2*s0,n*D*D),Fraction(2*sl,n*D*D*q),Fraction(-2*sq,n*D*D*q*q))

def f(p,a):return p[0]+p[1]*a+p[2]*a*a
def df(p,a):return p[1]+2*p[2]*a

old=Fraction(235738606580360009788056933,618970019642690137449562112)
a=Fraction(25,2**35);b=Fraction(1,2**27)
p1=poly(-8633);p2=poly(-23128);p3=poly(14144)
assert p1[0]==old and 0<a<b<1
assert p1[2]>0 and df(p1,a)<0  # decreasing on [0,a]
assert p2[2]<0 and df(p2,b)>0  # increasing on [a,b]
assert p3[2]<0 and f(p3,b)>old and f(p3,1)>old  # concave on [b,1]
delta=old-f(p1,a)
assert delta>0 and f(p2,a)>=old-delta
# Hence max(C_{-8633}, C_{-23128}, C_14144) >= old-delta for every alpha in [0,1].
new=Fraction(json.loads((P/'certificate.json').read_text())['exact_upper_bound'])
gain=old-new
assert gain>0 and gain<=delta
out={'family':'h_alpha=(1-alpha)*h + alpha*zero_padded_5_cell_box_average(h)',
     'alpha_range':'[0,1]','split_alpha_a':str(a),'split_alpha_b':str(b),
     'three_lags':[-8633,-23128,14144],
     'verified_assertions':['mass conservation and admissibility','p1 decreases on [0,a]','p2 increases on [a,b]','p3 concave with both endpoints greater than old bound on [b,1]','p2(a) >= p1(a)','new exact candidate gain<= upper bound'],
     'family_maximum_possible_improvement':str(delta),
     'candidate_improvement':str(gain),'residual_to_family_upper_bound':str(delta-gain),
     'global_exclusion':False,
     'scope':'fixed v7 witness, five-cell uniform smoothing, convex mixtures alpha in [0,1]'}
with localcontext() as ctx:
 ctx.prec=65
 out['family_ceiling_decimal']=str(Decimal(delta.numerator)/Decimal(delta.denominator))
 out['candidate_gain_decimal']=str(Decimal(gain.numerator)/Decimal(gain.denominator))
 out['residual_decimal']=str(Decimal((delta-gain).numerator)/Decimal((delta-gain).denominator))
(P/'family_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print('FAMILY_CERTIFICATE_PASS',json.dumps(out,indent=2))
