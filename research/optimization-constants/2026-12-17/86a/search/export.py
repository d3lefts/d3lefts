import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sys, json
from fractions import Fraction
import numpy as np
sol=np.load(sys.argv[1]); out=sys.argv[2]
cert=json.load(open(os.path.join(HERE,'..','upstream','sonny','cert_86a_ub.json')))
E=[Fraction(x) for x in cert['edges']]; polys=[list(map(int,q)) for q in cert['A']]
edges=np.array([float(x) for x in E]); h=np.diff(edges)
w=sol['w']; b=sol['b']; n=len(E)
rho=np.zeros(n); rho[1:-1]=2*w/(h[:-1]+h[1:])
D=10**15
R=[Fraction(0)]+[Fraction(int(round(v*D)),D) if v>1e-14 else Fraction(0) for v in rho[1:-1]]+[Fraction(0)]
nz=[i for i,r in enumerate(R) if r>0]; i0=nz[0]-1; i1=nz[-1]+1
E2=E[i0:i1+1]; R2=R[i0:i1+1]
A=[];B=[]
for q,bj in zip(polys,b):
    bq=Fraction(int(round(bj*D)),D)
    if bq>0: A.append(q); B.append(bq)
m=T=Fraction(0)
for i in range(len(E2)-1):
    a,c=E2[i],E2[i+1]; hi=c-a; m+=hi*(R2[i]+R2[i+1])/2; T+=hi*((2*a+c)*R2[i]+(a+2*c)*R2[i+1])/6
bound=T/m; ds=sum(bj*(len(q)-1) for q,bj in zip(A,B))
assert ds<m
s=lambda f: str(f.numerator) if f.denominator==1 else f"{f.numerator}/{f.denominator}"
json.dump({"edges":[s(x) for x in E2],"node_densities":[s(x) for x in R2],"A":A,"b":[s(x) for x in B],"bound":s(bound)},open(out,'w'))
print('knots',len(E2),'polys',len(A),'bound',float(bound),'degsum/m',float(ds/m))
print('below Sonny by', float(Fraction(304915878106842549628407996845,168884986026393934524567257088)-bound))
