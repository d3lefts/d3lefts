"""Integer verification of the degree-two triangle SOS in the Pauli algebra."""
from itertools import combinations

# phase exponent is modulo 4: XY=iZ, YZ=iX, ZX=iY.
def product(a,b):
    phase=0; out=[]
    for x,y in zip(a,b):
        if x==0 or y==0:out.append(x+y)
        elif x==y:out.append(0)
        else:
            out.append(6-x-y)
            phase+=1 if (x,y) in ((1,2),(2,3),(3,1)) else -1
    return tuple(out),phase%4

I=(0,0,0)
D={I:3}
for u,v in combinations(range(3),2):
    for axis in (1,2,3):
        D[tuple(axis if j in (u,v) else 0 for j in range(3))]=1

def verify(d):
    out={}
    for x,k in d.items():
        for y,v in d.items():
            z,p=product(x,y)
            a,b=out.get(z,(0,0))
            a+=((1,0,-1,0)[p])*k*v
            b+=((0,1,0,-1)[p])*k*v
            out[z]=(a,b)
    return {x:c for x,c in out.items() if c!=(0,0)}=={x:(6*v,0) for x,v in d.items()}

assert verify(D)
bad=dict(D);bad[(1,1,0)]=0
assert not verify(bad)
assert max(sum(i!=0 for i in t) for t in D)==2
print("PASS: (3I+T_12+T_13+T_23)^2 = 6(3I+T_12+T_13+T_23) in exact Pauli arithmetic.")
