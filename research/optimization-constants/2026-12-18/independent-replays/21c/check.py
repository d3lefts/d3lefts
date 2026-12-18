"""Independent Arb/Acb replay: no code imported from the pinned repository."""
import json
from pathlib import Path
from flint import arb as R, acb as C, ctx
ctx.prec=900
D=json.loads(Path(__file__).with_name('pinned.json').read_text())
p=R.pi()
kap=((10-2*R(5).sqrt()).sqrt()-2)/(R(5).sqrt()-1)
a=R(1)/3
U=2
m=337
N=32
def require(x,msg):
    if not x: raise ValueError(msg)
require(0<kap<1 and 4*a<p/2,'strip or coefficient')
def prove(t,x,y,r,c=kap):
    require(0<r<y and y+r<1 and 0<t<R(1)/4 and 480<x-r and x+r<481,'disk or time')
    # On either strip line, remove exp(± a Re z) and bound the rest.
    # Evenness supplies the same envelope on both half-lines.
    alpha=p*(4*a).cos()/5
    def theta(v,k=1):
        # ratio of consecutive n exp(-v n²) terms <= (1+1/k)e^(-v(2k+1)).
        q=(1+R(1)/k)*(-v*(2*k+1)).exp()
        require(q<1,'theta ratio')
        return k*(-v*k*k).exp()/(1-q)
    W=R(0)
    for j in range(80):
        l=R(j)/40; h=R(j+1)/40
        v=alpha*(4*l).exp(); T=sum(n*(-v*n*n).exp() for n in range(1,4))+theta(v,4)
        W += (1+h+h*h+a*a)*4*(4*h+h*h/4+a).exp()*T/40
    # For u>=2, 1+sqrt(u²+a²)+u²+a² <= exp(2u).
    # Derivative of 6u+u²/4-alpha*exp(4u) is <= -1 and decreasing.
    require(2*(-alpha*3*R(4*U).exp()).exp()<R(1)/2,'tail theta ratio')
    require(6+R(U)/2-4*alpha*(4*U+R(0)).exp() < -1,'tail slope')
    require(R(1)/2-16*alpha*R(4*U).exp()<0,'tail concavity')
    W += 8*(6*U+R(U)**2/4+a-alpha*R(4*U).exp()).exp()
    W *= 2
    poiss=2*W*(481*a).exp()/((2*p*a*m).exp()-1)
    M2=W*(-(x-r)*a).exp()
    require((R(1)/m)/(1-(-R(1)/m).exp()) < 2,"mesh tail factor")
    # Our nodes form the integer grid on the whole line; evenness folds it.
    # On the positive real half-line u>=2, use the same envelope with a=0.
    beta=p/5
    tail=32*(6*U+R(U)**2/4-beta*R(4*U).exp()).exp()
    theta_err=(4*U+1)*4*(4*U+R(U)**2/4).exp()*theta(beta,N+1)
    err=poiss+tail+theta_err
    require(err<R('1e-190'),'quadrature error')
    z=C(x,y); v=C(0); d=C(0)
    coeff=[0,1,c,-c,-1]
    for k in range(m*U+1):
        u=R(k)/m
        q=beta*(4*u).exp()
        S=sum(coeff[n%5]*n*(-q*n*n).exp() for n in range(1,N+1) if n%5)
        w=(4 if k==0 else 8)*(3*u+t*u*u).exp()*S/m
        v += w*(z*u).cos()
        d -= w*u*(z*u).sin()
    lhs=abs(v)+err+M2*r*r/2
    rhs=(abs(d)-err)*r
    require(lhs<rhs,'Rouche failed')
    return err,M2,v,d,lhs,rhs
args=[R(D[k]) for k in ('time','real','imag','radius')]
result=prove(*args)
for name,value in zip(('analytic error','second derivative bound','H','Hprime','Rouche LHS','Rouche RHS'),result):
    print(name,value)
for name,a2 in [('axis',args[:2]+[args[3],args[3]]),('center',[args[0],args[1]+R('1e-38'),*args[2:]]),('time',[args[0]+R('1e-34'),*args[1:]])]:
    try: prove(*a2)
    except ValueError as e: print('rejected',name,str(e))
    else: raise ValueError('control accepted '+name)
