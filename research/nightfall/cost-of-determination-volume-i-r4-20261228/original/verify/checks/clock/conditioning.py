"""Exact two-sided bound on the worst calibrated singular value of the
published fixed affine design. Standard Python only. No optimizer needed.
"""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
import json
here=Path(__file__).resolve().parent
def read(name):
    return json.loads((here/name).read_text())
def cross(u,v):
    return [u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
def weight(u,v):return sum(x*y for x,y in zip(u,v))
def vec(j,a,ts=(-1,0,1)):
    out=[]
    for t in ts:
        n=[0,-t,1,0]
        m=[t,-t*t,0,1]
        q=[weight(m,a)*x-weight(n,a)*y for x,y in zip(n[1:],m[1:])]
        out.extend(cross(j,q))
    return out
def axes(n):
    return [[int(i==k) for i in range(n)] for k in range(n)]
def check(name):
    certificate=read(name)
    den=certificate['denominator']
    nums=certificate['numerators']
    lo=Q(*certificate.get('lower',[1,4]))
    assert den>0 and lo>0 and len(nums)==18
    # Build nine output components from unit inputs, using the original profiles.
    cols=[vec(j,a) for j in axes(3) for a in axes(4)]
    Q0=[[weight(x,y) for y in cols] for x in cols]
    P=[[den*c for c in row] for row in Q0]
    for z,((i,j),(k,l)) in zip(nums,product(combinations(range(3),2),combinations(range(4),2))):
        for u,v,r in [(4*i+k,4*j+l,z),(4*i+l,4*j+k,-z)]:
            P[u][v]+=r
            P[v][u]+=r
    # Check coefficient-by-coefficient that z^T(P-den*Q0)z is zero
    # after substituting z_(i,k)=line_i*signal_k.
    coeff={}
    for i,j in product(range(12),repeat=2):
        index=tuple(sorted([i//4,j//4])+sorted([i%4,j%4]))
        coeff[index]=coeff.get(index,0)+P[i][j]-den*Q0[i][j]
    assert len(coeff)==60 and set(coeff.values())=={0}
    L=lo**2
    M=[[c*L.denominator-(i==j)*den*L.numerator for j,c in enumerate(row)] for i,row in enumerate(P)]
    # Fraction-free symmetric elimination. Positive pivots certify positive definiteness.
    previous=1
    minors=[]
    for k in range(12):
        w=M[k][k]
        assert w>0,(name,k,w)
        minors.append(w)
        for i,j in product(range(k+1,12),repeat=2):
            M[i][j],rem=divmod(w*M[i][j]-M[i][k]*M[k][j],previous)
            assert rem==0
        previous=w
    if 'leading_minors' in certificate: assert minors==certificate['leading_minors']
    print('PASS',name, '60 monomial coefficients, 12 positive exact pivots, gain >',lo)
    return lo
assert check('gram.json')==Q(1,4)
lo=check('gram_fine.json')
record=read('near_kernel.json')
j=record['line']
a=record['signal']
y=vec(j,a)
r=Q(weight(y,y),weight(a,a)*weight(j,j))
hi=Q(*record['upper'])
assert lo*lo<r<hi*hi
assert lo==Q(252478,10**6) and hi==Q(252479,10**6)
print('PASS witness ratio squared',r,'strictly between the squared endpoints')
# Dropping the t=0 pair leaves the Y coefficient invisible
# to a suitable line. Compute it directly instead of searching a grid.
a=[0,0,1,0]
# Both remaining m-gradients are (-1,0,1), n carries a unique Y component.
j=[-1,0,1]
assert not any(vec(j,a,(-1,1))) and any(vec(j,a))
print('PASS removing the central pair permits a nonzero null signal')
