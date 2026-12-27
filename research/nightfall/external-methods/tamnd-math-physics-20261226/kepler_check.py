"""Exact algebraic check of Physics3's eccentricity-energy identity and a fiber collision."""
import sympy as s
from fractions import Fraction as Q
x,y,u,v,r,mu=s.symbols('x y u v r mu', real=True)
h=x*v-y*u;E=(u*u+v*v)/2-mu/r;ex=v*h/mu-x/r;ey=-u*h/mu-y/r
# Identity holds modulo radial relation r^2=x^2+y^2 with nonzero r,mu.
assert s.cancel(ex**2+ey**2-(1+2*E*h*h/mu**2)-(x*x+y*y-r*r)/r**2)==0
assert s.expand((x*u+y*v)**2+h*h-(x*x+y*y)*(u*u+v*v))==0

def record(x,y,u,v):
 x,y,u,v=map(Q,(x,y,u,v));assert x*x+y*y==1
 h=x*v-y*u; E=(u*u+v*v)/2-1;es=(v*h-x,-u*h-y)
 return E,h,es
A=record(1,0,0,Q(1,2));B=record(0,1,Q(-1,2),0)
assert A[:2]==B[:2] and A[2]!=B[2]
assert sum(z*z for z in A[2])==sum(z*z for z in B[2])==1+2*A[0]*A[1]**2
print('SymPy',s.__version__,'PASS: eccentricity-energy and effective radial potential algebraic identities.')
print('Distinct rotated snapshots, mu=r=1:')
print(A,B)
