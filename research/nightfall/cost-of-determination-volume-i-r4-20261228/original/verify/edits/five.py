"""Verify the interpolation formula in Section 11.6 over exact rationals."""
from pathlib import Path
from itertools import product
import json
import sympy as sy
z=sy.symbols("z:5")
a,b,c,v=sy.symbols("a b c v")
def test(T):
    # Construct Lagrange columns directly from roots, without solving a system.
    t=sy.Symbol("t")
    col=[]
    for j in T:
        l=sy.Poly(sy.prod((t-i)/(j-i) for i in T if i!=j),t)
        col.append([l.nth(i) for i in (1,2,3)])
    u=[x-z[0] for x in z[1:]]
    B,C,D=[sum(x*q[k] for x,q in zip(u,col)) for k in range(3)]
    L=sum(x*f*g/h for x,(f,g,h) in zip(u,col))
    F=sy.expand(z[0]*(B*C-D*L))
    X=(0,)+T
    assert sy.expand(F.xreplace(dict(zip(z,[a+b*i+c*i*i for i in X])))-a*b*c)==0
    for s,j in product(range(3),range(5)):
        y=[a*i**s+(v if k==j else 0) for k,i in enumerate(X)]
        assert sy.expand(F.xreplace(dict(zip(z,y))))==0
    print('PASS clean identity and 15 planes on',X)
    return F
if __name__=='__main__':
    F=test((1,2,3,4))
    path=Path(__file__).resolve().parents[2]/"research"/"lifts.json"
    row=json.loads(path.read_text())[0]
    assert row['target']=='a*b*c'
    # This file contains only the ten given rational coefficients and monomials.
    import ast
    def poly(node):
        if isinstance(node,ast.Constant) and type(node.value)==int:return sy.Integer(node.value)
        if isinstance(node,ast.Name):return {str(q):q for q in z}[node.id]
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return -poly(node.operand)
        if isinstance(node,ast.BinOp):
            f={ast.Add:lambda x,y:x+y,ast.Sub:lambda x,y:x-y,ast.Mult:lambda x,y:x*y,
               ast.Div:lambda x,y:x/y,ast.Pow:lambda x,y:x**y}[type(node.op)]
            return f(poly(node.left),poly(node.right))
        raise ValueError('unexpected syntax')
    assert sy.expand(F-poly(ast.parse(row['lift'],mode='eval').body))==0
    assert len(sy.Poly(F,*z).terms())==10
    print('PASS all ten saved coefficients')
    test((-4,-1,1,4))
    test((sy.Rational(1,2),-2,7,-9))

