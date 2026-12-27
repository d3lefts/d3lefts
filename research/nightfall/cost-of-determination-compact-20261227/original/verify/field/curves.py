"""Conserved variables first, followed by a local fold in proper density.
Exact identities. Positive roots and the domains are specified in the proof."""
import sympy as sp
a,b,h,r,t,v=sp.symbols('a b h r t v',positive=True)
def zero(name,expr):
    assert sp.factor(sp.simplify(expr))==0,(name,expr)
    print('PASS',name)
# The constant-density candidate is smooth on a>h, b>0. No rest limit required.
f=r+b*sp.sqrt(1-h**2/a**2)
fa,fb=[sp.diff(f,z) for z in (a,b)]
zero('vertical branch equation',a*fa*fb+b*fb**2-b)
zero('vertical branch density',a**2*(1-fb**2)-h**2)
zero('vertical branch rest energy',f-b*fb-r)
zero('vertical chemical potential derivative',sp.diff(a*fa/h,b)-h/(a*sp.sqrt(a**2-h**2)))
# Stiff case f=(a^2+b^2/a^2)/2 on b<a^2
f=(a**2+b**2/a**2)/2
fa,fb=[sp.diff(f,z) for z in (a,b)]
zero('stiff branch equation',a*fa*fb+b*fb**2-b)
zero('stiff density',2*(f-b*fb)-a**2*(1-fb**2))
# Turning curve with rho'=(2+t)2t. Work near t=0, v=3/5.
g=(1-v**2)**(-sp.Rational(1,2))
n=1+t*t
m=2+t
rho=r+2*t*t+sp.Rational(2,3)*t**3
A=n*g
B=n*m*v*g**2
F=rho+B*v
M=sp.Matrix([A,B]).jacobian([t,v])
zero('turning chart direct determinant',M.det()-n*m*g**5*(2*t-n*v**2/m))
zero('turning point stays regular',M.det().subs({t:0,v:sp.Rational(3,5)})+sp.Rational(1125,1024))
# Differentiate the chart in two directions, then solve for conserved derivatives.
dF=sp.Matrix([[sp.diff(F,z) for z in (t,v)]])*M.inv()
zero('turning conserved energy derivative',dF[0]-m/g)
zero('turning conserved current derivative',dF[1]-v)
zero('turning clock equation',A*dF[0]*dF[1]+B*dF[1]**2-B)
zero('same density',n-n.subs(t,-t))
zero('distinct rest energies',rho-rho.subs(t,-t)-4*t**3/3)
print('13 exact chart and degeneracy checks passed.')
