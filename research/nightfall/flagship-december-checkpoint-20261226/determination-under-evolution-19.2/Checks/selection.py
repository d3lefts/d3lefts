"""Study 00, Theorem 8 and Corollary 9. Python >= 3.10.
Two independent rational calculations on planar models. The first clips
the half-difference polygon. The second enumerates score-space cells.
"""
from itertools import combinations, product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("enable assertions")

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def hull(points):
    def lower(seq):
        q=[]
        for p in seq:
            while len(q)>=2:
                x,y=q[-2]
                a,b=q[-1]
                if (a-x)*(p[1]-y)>(b-y)*(p[0]-x): break
                q.pop()
            q.append(p)
        return q
    p=sorted(set(points))
    return lower(p)[:-1]+lower(p[::-1])[:-1] if len(p)>1 else p

def clip(poly,A,b):
    out=[]
    for p,q in zip(poly,poly[1:]+poly[:1]):
        u=dot(p,A)-b
        v=dot(q,A)-b
        if u<=0: out.append(p)
        if (u<0<v) or (v<0<u):
            out.append(tuple((x*v-y*u)/(v-u) for x,y in zip(p,q)))
    assert out
    return hull(out)

def primal(K,g,reports):
    poly=hull([tuple(Q(a-b,2) for a,b in zip(p,q)) for p,q in product(K,repeat=2)])
    for A,e in reports:
        for sign in [1,-1]:
            poly=clip(poly,[sign*x for x in A],e)
    return max(dot(z,g) for z in poly)

def solve(equations):
    # Last column is the right hand side.
    mat=[[Q(x) for x in eq] for eq in equations]
    for i in range(len(mat)):
        p=next((j for j in range(i,len(mat)) if mat[j][i]),None)
        if p is None: return None
        mat[i],mat[p]=mat[p],mat[i]
        mat[i]=[x/mat[i][i] for x in mat[i]]
        for j in range(len(mat)):
            if j!=i:
                mat[j]=[x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
    return tuple(row[-1] for row in mat)

def dual(K,g,all_reports):
    # On each closed cell of coefficient signs and residual ordering the
    # dual loss is affine. Each cell is pointed (lies in one orthant).
    # Coordinates forced zero describe all restricted menus as faces.
    m=len(all_reports)
    forms=[[dot(A,p) for A,_ in all_reports]+[dot(g,p)] for p in K]
    walls=[tuple(int(i==j) for j in range(m+1)) for i in range(m)]
    walls.extend(tuple(a-b for a,b in zip(p,q)) for p,q in combinations(forms,2))
    costs={}
    for eq in combinations(walls,m):
        f=solve(eq)
        if f is None: continue
        residuals=[Q(p[-1])-dot(p,f) for p in forms]
        val=(max(residuals)-min(residuals))/2+sum(abs(y)*e for y,(_,e) in zip(f,all_reports))
        mask=sum(1<<i for i,x in enumerate(f) if x)
        costs[mask]=min(val,costs.get(mask,val))
    assert 0 in costs
    return costs

def check(K,g,reports):
    X=range(1<<len(reports))
    def chosen(mask):
        return [v for i,v in enumerate(reports) if mask&(1<<i)]
    def price(mask,mode):
        # Unit, unequal additive, and a shared setup cost.
        return [mask.bit_count(),sum((i+1) for i in range(len(reports)) if mask&(1<<i)),
                int(mask!=0)*2+int(bool(mask&3))+int(bool(mask&12))][mode]
    p={m:primal(K,g,chosen(m)) for m in X}
    d=dual(K,g,reports)
    values=sorted(set(p.values()))
    thresholds=set(values+[Q(0)]+[(a+b)/2 for a,b in zip(values,values[1:])])
    for m in X:
        assert p[m]==min(v for a,v in d.items() if a&m==a)
    # Dimension of the span of reports after restriction to the input's
    # affine hull, via minors of the centered observed values.
    mat=[[dot(A,p1)-dot(A,K[0]) for p1 in K[1:]] for A,e in reports]
    rank=int(any(any(row) for row in mat))
    if any(u[i]*v[j]!=u[j]*v[i] for u,v in combinations(mat,2)
           for i,j in combinations(range(len(K)-1),2)):rank=2
    for b in thresholds:
        good={m for m in X if p[m]<=b}
        supports={m for m in d if d[m]<=b}
        assert good=={m for m in X if any(a&m==a for a in supports)}
        if not good: continue
        for mode in range(3):
            best=min(price(m,mode) for m in good)
            assert min(price(m,mode) for m in supports)==best
            assert any(a.bit_count()<=rank and price(a,mode)==best for a in supports)
    return len(X),len(thresholds)*3

vertices=[[(0,0),(3,0),(0,2)], [(-1,-1),(-1,1),(1,1),(1,-1)],
          [(0,0),(1,1),(2,2)],[(0,0)],[(0,-2),(2,0),(1,3),(-1,0)]]
menus=[[],[((1,0),Q(0)),((1,0),Q(0)),((0,1),Q(1,5))],
       [((1,1),Q(1,4)),((-2,1),Q(2,7)),((1,0),Q(1,9)),((0,0),Q(0))],
       [((1,-1),Q(0)),((0,1),Q(2,5)),((1,1),Q(3,8)),((2,0),Q(1,4))]]
tests=[check(K,g,A) for K,g,A in product(vertices,[(1,0),(-1,3),(0,0)],menus)]
print('PASS',len(tests),'rational models,',sum(t[0] for t in tests),'fixed menu comparisons,',
      sum(t[1] for t in tests),'threshold/price cases including infeasible targets')
# Nonconvex counterexample. The record distinguishes the three points,
# but the dual sees their convex hull, which allows two targets at zero.
points=[(-1,1),(0,0),(1,1)]
assert all(x*x==y for x,y in points)
assert primal(points,(0,1),[((1,0),Q(0))])==Q(1,2)
assert min(dual(points,(0,1),[((1,0),Q(0))]).values())==Q(1,2)
print("PASS nonconvex control. Exact nonlinear error 0 vs affine error 1/2.")

