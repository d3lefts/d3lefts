"""Additional checks for Volume I, revision 4. No imports from the proof scripts."""
from itertools import product
import numpy as np
import sympy as sy
import re
from pathlib import Path
root=Path(__file__).resolve().parent
def audit_prices():
    # Decode the drawing. Store a purchase as a binary row and a test list as a bit set.
    lines=[s for s in (root/'paper/incidence.tex').read_text().splitlines() if s.startswith(r'\fill')]
    rows=np.array([[int(str(y) in re.findall(r'\([0-9.]+,([0-8])\) circle',s)) for y in range(8,-1,-1)]for s in lines],dtype=np.int16)
    assert rows.shape==(78,9) and (rows.sum(axis=1)==[5,5]+76*[6]).all()
    buys=np.array(list(product([0,1],repeat=9)),dtype=np.int16)
    valid=buys@rows.T>=5
    words=[sum(1<<int(i) for i in np.flatnonzero(p))for p in valid]
    full=(1<<len(rows))-1
    passing=[j for j,v in enumerate(words) if v==full]
    # Every incomplete test is contained in the set of tests passed by one false plan.
    # Taking inclusion-maximal sets thus covers every possible incomplete direct proof.
    false=set(words)-{full}
    maximal=sorted(v for v in false if not any((v|u)==u and v!=u for u in false))
    assert {full^v for v in maximal}=={1,2}
    prices=np.array(list(product([1,2,3],repeat=9)),dtype=np.int16)
    true_cost=(prices@buys[passing].T).min(axis=1)
    tied=np.zeros(len(prices),dtype=bool)
    for v in maximal:
        ok=[j for j,x in enumerate(words) if (x&v)==v]
        tied|=(prices@buys[ok].T).min(axis=1)==true_cost
    privateA=prices[:,(rows[0]>rows[1])].max(axis=1)
    privateB=prices[:,(rows[1]>rows[0])].max(axis=1)
    cut=np.minimum(privateA,privateB)
    assert np.array_equal(~tied,prices[:,-1]<cut)
    assert np.array_equal(true_cost,prices[:,:8].sum(axis=1))
    print('Cover-derived maximal incomplete lists:',len(maximal))
    print('Positive price vectors tested:',len(prices),'forcing completeness:',np.count_nonzero(~tied),
          'ties at threshold:',np.count_nonzero(prices[:,-1]==cut))
def audit_graph():
    # Work at a point. Matrix entries and time derivatives are independent symmetric slots.
    # Ordinary polarized tests avoid using any anticommuting-variable implementation.
    n=3
    def vec(f):return sy.Matrix(sy.symbols(f+'0:3'))
    def sym(f):
        return sy.Matrix(n,n,lambda i,j:sy.Symbol(f+str(min(i,j))+str(max(i,j))))
    a=vec('a'); G=sym('Q'); G1=sym('R'); G2=sym('S')
    profiles=[(sy.Symbol(x),vec('d'+x)) for x in 'mnl']
    def act(p,f):
        u,g=p
        return sum(g[i]*f.diff(a[i]) for i in range(n))+sum(
            u*(G1[i,j]*f.diff(G[i,j])+G2[i,j]*f.diff(G1[i,j]))
            for i in range(n) for j in range(i,n))
    b=a.dot(G*a)/2
    def U(p,q):return (G*a).dot(q[0]*p[1]-p[0]*q[1])
    m,k,l=profiles
    u=U(m,k)
    assert sy.expand(act(m,k[0]*b)-act(k,m[0]*b)-u)==0
    assert sy.expand(act(m,U(k,l))+act(k,U(l,m))+act(l,u))==0
    # The primitive for the tensor quadratic can also be integrated along a -> t a.
    t=sy.Symbol('t')
    assert sy.expand(sy.integrate(a.dot(G*(t*a)),(t,0,1))-b)==0
    # The horizontal term can be nonzero at a point despite integrating to zero.
    x=sy.Symbol('x'); curve=x**2*(1-x)**2
    v=curve**2*(curve*sy.diff(x*curve,x)-(x*curve)*sy.diff(curve,x))/2
    div=sy.diff(v,x)
    assert div.subs(x,sy.Rational(1,3))!=0 and sy.integrate(div,(x,0,1))==0
    print('Quadratic slope example: alternating signs, cyclic closure and radial factor verified symbolically.')
    print('One-coordinate horizontal example: nonzero divergence with vanishing integral.')
if not __debug__:raise SystemExit('Run with assertions enabled')
audit_prices()
audit_graph()
