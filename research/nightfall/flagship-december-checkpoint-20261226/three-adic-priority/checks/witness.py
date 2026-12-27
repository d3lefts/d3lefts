"""Small exact checks independent of the exhaustive C++ matrix recurrence.
Requires Python 3 and SymPy. Throws on failure. No phase sampling.
"""
import itertools as it
import sympy as s

def check(condition):
    if not condition:
        raise ArithmeticError("failed identity")

i=s.I
z=s.Symbol("z",nonzero=True)
x,y,t=s.symbols('x y t',real=True)
R=s.Matrix([[1+i,1-i],[1-i,1+i]])/2
U=s.diag(R,z)
S=s.eye(3)[:,[0,2,1]]
L=s.diag(R.H,1/z)*S*U*S
target=(t-1)*(t*t+(s.Rational(1,2)-(z+1/z)/2-(z-1/z)/(2*i))*t+1)
check(s.cancel((s.eye(3)*t-L).det()-target)==0)
print("PASS orientation polynomial for formal z with conjugate z = 1/z")
X=s.Matrix([[0,1],[1,0]])
check(R**2==X)
A=s.diag(R,z,0)
B=s.zeros(4);B[0,3]=1
check((s.diag(R.H,1/z,0)*A+B.H*B).applyfunc(s.expand)==s.eye(4))
check(A**4==s.diag(1,1,z**4,0))
print("PASS fourth power and instrument completeness")
# Separate construction by tensor product, conjugated by bit permutations.
bits=list(it.product([0,1],repeat=3))
def pair_matrix(tag):
    a,b=int(tag[0])-1,int(tag[1])-1
    c=3-a-b
    T=s.zeros(8)
    for l,w in enumerate(bits):
        T[bits.index((w[a],w[b],w[c])),l]=1
    return T.T*s.kronecker_product(A,s.eye(2))*T
for word,allowed in [('12 13 23 23 13',4),('12 13 23 23 13 13 23',2),
                     ('12 31 23 23 31 21 32 32 21 13',0)]:
    M=s.eye(8)
    for tag in word.split():
        M=(pair_matrix(tag)*M).applyfunc(s.expand)
    nonzero=[r for r in range(8) if any(M[r,:])]
    check(nonzero==list(range(allowed)))
    prob=s.cancel(s.expand((M*M.conjugate().subs(s.conjugate(z),1/z).T).trace()/8))
    print("PASS length",len(word.split()),"possible rows",nonzero,"quiet probability on I/8",prob)
    check(prob=={4:s.Rational(3,8),2:s.Rational(1,4),0:0}[allowed])
# A and B report unchanged = 0 or the surviving spectator index.
pairs=[(a,b) for a in range(1,4) for b in range(1,4) if a!=b]
def signature(a,b,g):
    r=6-a-b
    return (r if g in (0,1) else 0,r if g in (0,2) else 0,int(a>b))
sig=[signature(a,b,g) for a,b in pairs for g in range(3)]
check(len(set(sig))==18)
check(sum(a==0 for a,_,__ in sig)==6)
check([len({b for a,b,_ in sig if a==u}) for u in range(4)]==[3,2,2,2])
print("PASS 18 signatures, 6 have A=0, conditional B alphabet sizes 3,2,2,2")
# Rotation product trace.
Rx=s.Matrix([[1,0,0],[0,0,-1],[0,1,0]])
Rz=s.Matrix([[x,-y,0],[y,x,0],[0,0,1]])
check((Rx*Rz).trace()==x)
print("PASS product trace is the real part of the one-qubit phase")

third=(-1-i*s.sqrt(3))/2
c=(x+y-s.Rational(1,2))/2
check(s.expand(third**3)==1 and s.expand(third**16)!=1)
check(s.expand(third**4)==third)
check(c.subs({x:s.Rational(-3,5),y:s.Rational(4,5)})==s.Rational(-3,20))
check(c.subs({x:s.re(third),y:s.im(third)})<0)
check(s.simplify(s.sqrt(1-c.subs({x:1,y:0})**2)/2)==s.sqrt(15)/8)
print("PASS order-three example, draft orientation and z=1 control")
