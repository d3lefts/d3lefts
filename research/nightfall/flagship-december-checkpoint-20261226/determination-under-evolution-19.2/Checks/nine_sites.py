"""Independent finite calculation for The Price of a Missing Correlation.
CPython 3.10+, standard library. Run with assertions enabled.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations

import sys
if not __debug__:raise SystemExit("Run without -O")
print(sys.version.split()[0], "exact integer / rational replay")
W=int.bit_count
bits=range(512)
code=[x for x in bits if all(W(x&m)%2==0 for m in (7,56,448,73,146,292))]
assert len(code)==16 and Counter(map(W,code))=={0:1,4:9,6:6}
R=[x for x in code if W(x)==4]
B=[x for x in code if W(x)==6]
assert all(len({x&r for x in code})==16 for r in R+B)
# Trace one matrix unit on every support. Singletons in an output
# matrix entry are the corresponding independent measurements.
units=[(x,y) for x in code for y in code]
direct=set()
for k in range(1,7):
    for z in bits:
        if W(z)!=k:continue
        pos=defaultdict(list)
        for x,y in units:
            if (x^y)&~z==0:pos[x&z,y&z].append((x,y))
        direct.update(q[0] for q in pos.values() if len(q)==1)
    if k==4:
        two={(x,w) for x,y in direct for v,w in direct if y==v}
        assert len(direct)==160 and len(two)==256
    if k>=4:
        assert direct=={(x,y) for x,y in units if W(x^y)<=k}
print("PASS code, singleton matrix entries and depth-two products 160 -> 256")
def sgn(x,b):return 1-2*(W(x&b)%2)
def spectrum(s):
    g=tuple(b for b in code if b&~s==0)
    rows={tuple(sgn(x,b) for b in g) for x in bits}
    assert len(rows)==len(g)
    return tuple(sorted((sum(t for t,b in zip(row,g) if W(b)==4),
                         sum(t for t,b in zip(row,g) if W(b)==6)) for row in rows))
types=defaultdict(set)
for z in bits:types[W(z)].add(spectrum(z))
assert len(types)==10
assert [len(types[k]) for k in range(10)]==[1,1,1,1,2,2,3,2,1,1]
verts=Counter((F(x,9),F(y,6)) for x,y in spectrum(511))
assert sorted(verts.values())==[1,6,9] and len(verts)==3
print("PASS all 512 subsets, joint shell means and multiplicities",verts)
for k in range(4,10):
    print(k,[dict(Counter(s)) for s in sorted(types[k])])
def matrix(a,t):
    entry={0:F(1,16),4:a/16,6:t/16}
    return [[entry[W(x^y)] for y in code] for x in code]
def psd(A):
    # Exact Schur recursion, including singular end points.
    while A:
        if any(A[i][i]<0 for i in range(len(A))):return False
        row=A[0]
        if row[0]==0:
            if any(row):return False
            A=[v[1:] for v in A[1:]]
        else:
            A=[[v[j]-v[0]*row[j]/row[0] for j in range(1,len(A))] for v in A[1:]]
    return True
def marginal(A,z):
    d=defaultdict(F)
    for i,x in enumerate(code):
        for j,y in enumerate(code):
            if (x^y)&~z==0:d[x&z,y&z]+=A[i][j]
    return {k:v for k,v in d.items() if v}
for a in [F(-1,3),F(0),F(1,16),F(1,9),F(1,2),F(1)]:
    lo=max(-(1+9*a)/6,(3*a-1)/2)
    hi=(1+a)/2
    A,C=matrix(a,lo),matrix(a,hi)
    assert psd(A) and psd(C)
    assert not psd(matrix(a,lo-F(1,10000))) and not psd(matrix(a,hi+F(1,10000)))
    assert all((marginal(A,z)==marginal(C,z))==(lo==hi or not any(b&~z==0 for b in B)) for z in bits)
    print("PASS endpoint pairs and outside controls",a,lo,hi)
assert not psd(matrix(F(1,9),F(-1,3)-F(1,100000)))
print("PASS 6 pairs x 512 direct partial traces, exact Schur PSD and 12 endpoint rejections")
# Independent elimination. Construct the difference body from the joint
# means. Orient each supporting line by testing all pairs of vertices.
D={(x-z,y-w) for x,y in verts for z,w in verts}
facets=set()
for (x,y),(z,w) in combinations(D,2):
    for sign in [-1,1]:
        p,q=sign*(w-y),sign*(x-z)
        c=p*x+q*y
        if c>0 and all(p*h+q*d<=c for h,d in D):
            facets.add((p/c,q/c,F(0),F(1)))
assert len(facets)==6
def tests(spec):
    # Variation is the maximum over all events, so no hard-coded norms.
    sums={(0,0)}
    for x,y in spec:sums |= {(v+x,w+y) for v,w in sums}
    return {(F(x,len(spec)),F(y,len(spec)),F(2),F(0)) for x,y in sums}
def minimize(k):
    # inequalities p*h+q*d <= r*epsilon+s
    planes=set(facets)
    for spec in types[k]:planes |= tests(spec)
    lower=[x for x in planes if x[0]<0]
    upper=[x for x in planes if x[0]>0]
    bounds={(q,r,s) for p,q,r,s in planes if p==0}
    for p,q,r,s in upper:
        for e,f,g,j in lower:bounds.add((q/p-f/e,r/p-g/e,s/p-j/e))
    assert all(r>=0 and s>=0 for q,r,s in bounds)
    lines={(r/(2*q),s/(2*q)) for q,r,s in bounds if q>0}
    # Remove dominated lines. Find the active interval of each by exact intersections.
    byslope={}
    for a,b in lines:byslope[a]=min(b,byslope.get(a,b))
    lines=sorted(byslope.items())
    ans=set()
    for a,b in lines:
        l=max([F(0)]+[(b-v)/(u-a) for u,v in lines if u>a])
        h=min([F(1)]+[(v-b)/(a-u) for u,v in lines if u<a])
        if l<h:ans.add((a,b))
    return ans
flat=(F(0),F(2,3))
direct=(F(2),F(0))
arms={4:{(1,F(4,9))},5:{(1,F(4,9))},6:{direct},
      7:{direct,(F(4,5),F(16,45))},8:{direct,(1,F(2,9))},9:{(F(4,3),0)}}
for k in range(10):
    got=minimize(k)
    assert got==({flat}|arms.get(k,set())),(k,got)
    print("PASS",k,"lower envelope of",", ".join(f"{a}*eps+{b}" for a,b in sorted(got,reverse=True)))
# Reconstruct the estimators on each ambient X-eigenstate, using products
# of commuting flip projectors, without imposing a code-space promise.
for n in (7,8):
    active=[]
    for z in bits:
        if W(z)!=n:continue
        r=[x for x in R if x&~z==0]
        b=[x for x in B if x&~z==0]
        if b: active.append((r,b))
    assert len(active)=={7:18,8:9}[n]
    for x in bits:
        a=F(sum(sgn(x,m) for m in R),9)
        t=F(sum(sgn(x,m) for m in B),6)
        vals=[int(all(sgn(x,m)==1 for m in (r+b if n==7 else b))) for r,b in active]
        # At eight sites both six-flips multiply to a four-flip.
        p=F(sum(vals),len(active))
        assert 4*p==1+(2*a+t if n==7 else a+2*t)
        assert abs(t-(1+9*a)/18)<=F(4,9)
        assert abs(t-((4*p-1+F(2,9))/5 if n==7 else (4*p-1+F(1,9))/4))<={7:F(16,45),8:F(2,9)}[n]
print("PASS projector identities and bias bounds on 512 ambient eigenvectors")
print("PASS nine-site recovery, exact for the listed finite calculations")

