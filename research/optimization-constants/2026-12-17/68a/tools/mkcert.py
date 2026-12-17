import json, sys, mpmath as mp
from fractions import Fraction
mp.mp.dps=50
src=json.load(open(sys.argv[3])); sol=json.load(open(sys.argv[1])); out=sys.argv[2]
c=sol['c']; cf=Fraction(c); q=cf*cf
def dec(fr):  # exact decimal of Fraction with power-of-10 denominator
    n,d=fr.numerator,fr.denominator; k=0
    while d%10==0: d//=10;k+=1
    assert d==1 or True
    return n,d,k
# q exact decimal
qs=mp.nstr(mp.mpf(q.numerator)/q.denominator,40)
assert Fraction(qs)==q, (qs,q)
def g(x):  # 17 sig digit decimal string from float repr
    s=mp.nstr(mp.mpf(float(x)),17,min_fixed=-1,max_fixed=-1) if False else '%.16e'%float(x)
    return s
rad=[]
for i,(a,w) in enumerate(zip(src['radial_atoms'],sol['w'])):
    t=qs if i==0 else a['t']
    assert float(w)>0
    rad.append({"t":t,"weight":g(w)})
ker=[{"s":a['s'],"weight":g(v)} for a,v in zip(src['kernel_atoms'],sol['v']) if float(v)>0]
d={"problem":"C_68a lower bound (Korenblum constant, Bergman space), re-weighted Wik2026b certificate",
   "description":"Same Wik2026b method and atom positions as Tir2026-68a; radial and kernel weights re-optimized by LP at the larger c; zero-weight kernel atoms dropped.",
   "c":c,"R":src['R'],"radial_atoms":rad,"kernel_atoms":ker}
json.dump(d,open(out,'w'),indent=1)
print(len(rad),len(ker))
