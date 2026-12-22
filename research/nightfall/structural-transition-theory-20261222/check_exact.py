"""Exact finite checks. Python 3 + SymPy. No floating-point computation."""
import sympy as s
from itertools import combinations, product, permutations
from math import factorial
import json, random, sys

def exps(n,d):
    if n==1: return [(d,)]
    return [(i,)+t for i in range(d+1) for t in exps(n-1,d-i)]
def mon(v,e): return s.prod(x**a for x,a in zip(v,e))

# Independent evaluator: monomial slot assignment, not the derivative proof.
def polar_terms(h,x,d):
    terms=[]
    for e,c in s.Poly(h,*x).terms():
        labels=(0,)*(d-sum(e))+tuple(i+1 for i,m in enumerate(e) for _ in range(m))
        ps=sorted(set(permutations(labels)))
        terms.append((c/len(ps),ps))
    return terms
def evaluate(terms,slots):
    return sum(c*sum(s.prod(slots[j][i] for j,i in enumerate(perm)) for perm in ps) for c,ps in terms)
def finite_diff(h,x,slots):
    d=len(slots)
    ans=0
    for n in range(d+1):
        for S in combinations(range(d),n):
            w=[sum(slots[j][k] for j in S) for k in range(len(x)+1)]
            for e,c in s.Poly(h,*x).terms():
                ans+=(-1)**(d-n)*c*w[0]**(d-sum(e))*mon(w[1:],e)
    return ans/factorial(d)
def vprime(x,q):
    x=s.Rational(x)
    if not x: return float('inf')
    a,b=map(abs,map(int,x.as_numer_denom()))
    n=0
    while a%q==0: a//=q; n+=1
    while b%q==0: b//=q; n-=1
    return n

rng=random.Random(22122026)
a,b,c,t=s.symbols('a b c t')
cases=[
    ('axes_r2',(a,b,c),a*b*c,2,[(t,0,0),(0,t,0),(0,0,t)]),
    ('axes_r3',(a,b,c),a*a*b*b*c,3,[(t,0,0),(0,t,0),(0,0,t)]),
    ('parabola',(a,b),(b-a*a)**2,2,[(t,t*t)]),
    ('translated_axes',(a,b,c),(a-1)*(b+2)*(c-3),2,[(t,-2,3),(1,t,3),(1,-2,t)]),
]
counts=dict(diagonal=0,finite_difference=0,symbolic_corrupt_block=0,edit_masks=0,valuation=0,valuation_equality=0)
for name,x,h,r,components in cases:
    p=len(x); d=s.Poly(h,*x).total_degree(); terms=polar_terms(h,x,d)
    assert s.expand(evaluate(terms,[(1,)+x]*d)-h)==0
    counts['diagonal']+=1
    # Compare two independent formulas, including nonhomogeneous and rational values.
    for _ in range(8):
        slots=[(s.Integer(1),)+tuple(s.Rational(rng.randint(-4,4),rng.randint(1,5)) for i in x) for j in range(d)]
        assert evaluate(terms,slots)==finite_diff(h,x,slots)
        counts['finite_difference']+=1
    for base in components:
        for n in range(r):
            for S in combinations(range(d),n):
                slots=[(1,)+tuple(base) for j in range(d)]
                for j in S:
                    ds=s.symbols('delta%d_0:%d'%(j,p))
                    slots[j]=(1,)+tuple(z+w for z,w in zip(base,ds))
                assert s.expand(evaluate(terms,slots))==0
                counts['symbolic_corrupt_block']+=1
    mats=[s.Matrix([[i**k for k in range(p)] for i in range(j*p,(j+1)*p)]) for j in range(d)]
    inv=[M.inv() for M in mats]
    q=19
    assert all(vprime(z,q)>=0 for L in inv for z in L)
    for base in components:
        u=s.Matrix([s.sympify(z).subs(t,2) for z in base])
        enc=list(s.Matrix.vstack(*[M*u for M in mats]))
        for n in range(r):
            for S in combinations(range(p*d),n):
                vals=enc.copy()
                for i in S: vals[i]+=rng.randint(1,9)
                slots=[(1,)+tuple(L*s.Matrix(vals[j*p:(j+1)*p])) for j,L in enumerate(inv)]
                assert evaluate(terms,slots)==0
                counts['edit_masks']+=1
        for n in range(r):
            for S in combinations(range(d),n):
                for depth in (1,2):
                    slots=[]
                    for j in range(d):
                        v=u+s.Matrix([rng.randint(1,9)*(1 if j in S else q**depth) for _ in range(p)])
                        slots.append((1,)+tuple(v))
                    val=vprime(evaluate(terms,slots),q)
                    assert val>=(r-n)*depth
                    counts['valuation']+=1
                    counts['valuation_equality']+=int(val==(r-n)*depth)

# Taylor kernel via elimination, independently of polarization. Union of axes.
x=s.symbols('x0:3'); u=s.symbols('u0:3'); y=s.symbols('y0:3')
G=s.groebner([x[0]*x[1],x[0]*x[2],x[1]*x[2]]+
             [mon(u,e) for e in exps(3,2)]+
             [yi-xi-ui for yi,xi,ui in zip(y,x,u)],*x,*u,*y,order='lex')
elim=[g for g in G.exprs if g.free_symbols<=set(y)]
expected=[y[0]*y[1]*y[2],y[0]**2*y[1]**2,y[0]**2*y[2]**2,y[1]**2*y[2]**2]
assert s.groebner(elim,*y)==s.groebner(expected,*y)

# Exhaustive finite exact audit of the minimal monomial classification for axes.
axis_monomial_cases=0
for p in range(2,6):
    for r in range(1,5):
        for e in product(range(r+2),repeat=p):
            m=max(e)
            inside=lambda v: sum(v)-max(v)>=r
            minimal=inside(e) and all(not inside(tuple(z-(i==j) for i,z in enumerate(e)))
                                      for j in range(p) if e[j])
            predicted=(sum(e)-m==r and e.count(m)>=2)
            assert minimal==predicted
            if minimal: assert sum(e)<=2*r
            axis_monomial_cases+=1

# Exact rank and explicit lifts at P=5. Direct plane-parametrization constraints.
def axes_matrix(P,d):
    z=s.symbols('z:'+str(P)); a=s.symbols('a:3'); u,v=s.symbols('u v')
    E=s.Matrix([[i**j for j in range(3)] for i in range(P)])
    M=exps(P,d); A=exps(3,d); rows=[]
    for i,j in product(range(P),range(3)):
        vals=[E[k,j]*u+(v if k==i else 0) for k in range(P)]
        polys=[s.Poly(mon(vals,e),u,v) for e in M]
        rows.extend([[q.coeff_monomial(u**l*v**(d-l)) for q in polys] for l in range(d+1)])
    C=s.Matrix(rows)
    N=C.nullspace()
    restrictions=[s.Poly(mon(E*s.Matrix(a),m),*a) for m in M]
    R=s.Matrix([[q.coeff_monomial(mon(a,e)) for q in restrictions] for e in A])
    B=R*s.Matrix.hstack(*N) if N else s.zeros(len(A),0)
    ans=dict(P=P,d=d,columns=len(M),rows=C.rows,kernel=len(N),image_rank=B.rank(),targets={})
    for target in ([(1,1,1)] if d==3 else [(2,2,0),(2,0,2),(0,2,2)]):
        vtarget=s.Matrix([int(e==target) for e in A])
        ok=B.row_join(vtarget).rank()==B.rank()
        rec={'included':ok}
        if ok:
            coeff=B.gauss_jordan_solve(vtarget)[0]
            coeff=coeff.subs({v:0 for v in coeff.free_symbols})
            coeff=s.Matrix.hstack(*N)*coeff
            assert C*coeff==s.zeros(C.rows,1)
            assert R*coeff==vtarget
            F=sum(k*mon(z,e) for k,e in zip(coeff,M))
            # Independent actual substitutions verify each stored polynomial.
            for i,j in product(range(P),range(3)):
                vals=[E[k,j]*u+(s.Symbol('w') if k==i else 0) for k in range(P)]
                assert s.expand(F.subs(dict(zip(z,vals)),simultaneous=True))==0
            assert s.expand(F.subs(dict(zip(z,E*s.Matrix(a))),simultaneous=True)-mon(a,target))==0
            rec['lift']=str(F)
        else:
            witnesses=[w for w in B.T.nullspace() if (w.T*vtarget)[0]!=0]
            w=witnesses[0]
            assert w.T*B==s.zeros(1,B.cols)
            rec['separating_row']=[str(t) for t in w]
        ans['targets'][str(target)]=rec
    return ans
rank_cases=[axes_matrix(4,3),axes_matrix(5,3),axes_matrix(5,4)]
assert rank_cases[0]['kernel']==0 and rank_cases[1]['targets']['(1, 1, 1)']['included']
cutoff=5 if all(v['included'] for v in rank_cases[2]['targets'].values()) else 6
print(json.dumps(dict(counts=counts,axis_monomial_cases=axis_monomial_cases,taylor_elimination_basis=[str(z) for z in elim],
  axes_rank_cases=rank_cases,axes_exact_cutoff=cutoff,python=sys.version.split()[0],
  sympy=s.__version__,scope='author-side exact computations, not independent human review or Lean'),sort_keys=True,indent=2))
