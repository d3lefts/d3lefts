"""Check signs in Corollary 42.2 with exact polynomial differential operators.
No truncation of intermediate products. This finite test does not concern
existence of a state, continuity, or the infinite-dimensional obstruction.
"""
import sympy as s
from itertools import combinations
from fractions import Fraction as F

if not __debug__: raise RuntimeError("Enable assertions")
x = s.Matrix(s.symbols('x:3'))
z = s.Symbol('z')  # formal i*hbar
e = [s.eye(3).col(i) for i in range(3)]
A = s.Matrix([[2,-1,0],[-1,2,-1],[0,-1,2]])
D = s.Matrix([[0,1,-1],[-1,0,2],[1,-2,0]])
E = s.Matrix([[2,1,0],[3,-1,-2],[1,0,2]])  # also test the full transpose
def X(f):
    return lambda w: x.dot(f)*w
def P(g):
    return lambda w: -z*sum(gi*w.diff(xi) for gi,xi in zip(g,x))
def H(w):
    return (sum(P(f)(P(f)(w)) for f in e) + x.dot(A*x)*w)/2
def J(M):
    v = M*x
    def action(w):
        return sum((P(f)(vi*w)+vi*P(f)(w))/2 for f,vi in zip(e,v))
    return action
def test(T,U,V):
    global count
    for w in probes:
        assert s.expand(T(U(w))-U(T(w))-z*V(w))==0
        count+=1
probes = [s.Integer(1), *x, *(x[i]*x[j] for i in range(3) for j in range(i,3))]
count=0
for f in e:
    for g in e:
        test(X(f),P(g),lambda w:f.dot(g)*w)
        test(X(f),X(g),lambda w:0)
        test(P(f),P(g),lambda w:0)
    test(H,X(f),P(-f))
    test(H,P(f),X(A*f))
    for M in (D,E):
        test(J(M),X(f),X(-M.T*f))
        test(J(M),P(f),P(M*f))
print('CCR and wave and spatial actions:',count,'polynomial comparisons')

# Independently enumerate the probabilities and sharp rank for the quartets.
A,B=set(range(4)),set(range(4,8))
succeed=[{a,b} for a in A for b in B]
fail=[A,B]
def rate(feat,states):
    return F(sum(bool(feat & u) for u in states),len(states))
tallies={}
for n in (1,2):
    for feat in map(set,combinations(range(8),n)):
        k='single' if n==1 else ('cross' if feat&A and feat&B else 'within')
        pair=rate(feat,succeed),rate(feat,fail)
        assert pair[0]<=pair[1] and pair==tallies.setdefault(k,pair)
assert tallies=={'single':(F(1,4),F(1,2)),'within':(F(1,2),F(1,2)),'cross':(F(7,16),1)}
triples=[set(t) for g in (A,B) for t in combinations(g,3)]
for mask in range(256):
    S={i for i in range(8) if (mask>>i)&1}
    assert (sum(bool(S&t) for t in triples)>4)==bool(S&A and S&B)
print('Quartets: 36 one- and two-label features, 256 purchases with rank-three score')

