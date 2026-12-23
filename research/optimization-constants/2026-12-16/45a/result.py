from fractions import Fraction as F
from decimal import Decimal,localcontext
import json
old=F(json.load(open('certs/c45-51-profile/result.json'))['runs']['vec_400']['S_exact_of_parts'])
assert old==F(141020067608644857,1<<58)
n,d=map(int,open('gap2.out'))
assert d==1<<180 and n>0
correction=F(n,d)*F(4,15*673)
upper=old-correction
target=F("0.489260965")
assert F("0.4892609643")<upper<target<old
with localcontext() as ctx:
 ctx.prec=38
 dec=lambda v:Decimal(v.numerator)/v.denominator
 print("Certified correction >=",dec(correction))
 print("Upper bound <=",dec(upper),"<",float(target))
 print("Exact upper:",upper)
