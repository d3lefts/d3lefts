"""Pure Python. Check the rational certificates from sampled VALUES only.
Does not import the constructor, polynomial expansion, rank or dual code."""
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
from math import lcm
import json
data=json.loads(Path(__file__).with_name('witness.json').read_text())
assert __debug__ and data['original']==list(range(-4,5))
assert data['replaced']==list(range(-4,4))+[5]
def scale(items):
    den=lcm(*(row[-1] for row in items))
    assert den>0 and all(row[-1]>0 for row in items)
    return den,[(*r,a*(den//b)) for *r,a,b in items]
D,lift=scale(data['lift'])
def F(v):
    return sum(c*v[i]*v[j]*v[k]for i,j,k,c in lift)
Y=data['replaced']
for x in product(range(4),repeat=6):
    z=[sum(a*t**s for s,a in enumerate(x)) for t in Y]
    assert F(z)==D*x[1]*x[3]*x[4]
for s,j,h in product(range(6),range(9),range(4)):
    assert F([t**s+(i==j)*h for i,t in enumerate(Y)])==0
print('Lift verified by the 4^6 tensor grid and four samples on each of 54 planes.')
X=data['original']
V=[[t**s for t in X]for s in range(6)]
U,plane=scale(data['plane_combination'])
L,clean=scale(data['clean_obstruction'])
assert L==1 and len(clean)==5 and all(i<j<k for i,j,k,c in clean)
assert {(i,j,k):c for i,j,k,c in clean}=={(1,2,3):-34560,(1,2,5):576,(1,3,4):1152,(2,3,5):-820,(3,4,5):273}
assert all(0<=s<6 and 0<=j<9 and 0<=r<=3 for s,j,r,c in plane)
for i,j,k in combinations_with_replacement(range(9),3):
    def mon(z):return z[i]*z[j]*z[k]
    def plane_coeff(s,a,r):
        e=[int(t==a)for t in range(9)]
        X0=mon(V[s]); X3=mon(e)
        plus=mon([x+y for x,y in zip(V[s],e)])
        minus=mon([x-y for x,y in zip(V[s],e)])
        return (X0,(plus-minus)//2-X3,(plus+minus)//2-X0,X3)[r]
    def clean_coeff(I):
        return sum((-1)**(3-r)*mon([sum(V[t][a]for t in J)for a in range(9)])
                   for r in range(4)for J in combinations(I,r))
    lhs=sum(c*clean_coeff((a,b,d))for a,b,d,c in clean)
    rhs=sum(c*plane_coeff(s,a,r)for s,a,r,c in plane)
    assert U*lhs==L*rhs
print('Obstruction checked on all 165 cubic monomials by signed evaluations.')
print('PASS direct certificates, no polynomial software or matrix solver needed.')
