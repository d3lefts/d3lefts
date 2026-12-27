#!/usr/bin/env python3
"""Independent exact-rational verification of a two-stage Boolean-preserving approximation identity.
Finite counterexample search/normalization check, not a general proof.
"""
from fractions import Fraction as F
from itertools import product
import json

# Finite nonuniform product space: 3 states by 3 states; Boolean interaction-degree at most 2.
p1=(F(1,2), F(1,3), F(1,6))
p2=(F(1,4), F(1,2), F(1,4))
P1=((0,1),(2,))
P2=((0,1),(2,))
mu={(a,b):p1[a]*p2[b] for a,b in product(range(3),repeat=2)}
g=lambda a,b:int(a==b)
cell1=lambda a:0 if a<2 else 1
cell2=lambda b:0 if b<2 else 1
# Exactly compute 2 E Var(g | partition-cell vector).
H={}
for a,b in mu:
    c=(cell1(a),cell2(b))
    H.setdefault(c,[]).append((mu[a,b],g(a,b)))
cond_var=F(0)
for c,pairs in H.items():
    mass=sum((w for w,_ in pairs),F(0))
    mean=sum((w*y for w,y in pairs),F(0))/mass
    cond_var+=sum((w*(y-mean)**2 for w,y in pairs),F(0))

# Independently choose one representative for each of the four cells.
# There are 2*1*2*1 = 4 representative combinations.
random_error=F(0)
for rep1 in P1[0]:
  for rep2 in P2[0]:
    # conditional sampling probability within each cell
    w=(p1[rep1]/(p1[0]+p1[1]))*(p2[rep2]/(p2[0]+p2[1]))
    for a,b in mu:
        ar=rep1 if cell1(a)==0 else 2
        br=rep2 if cell2(b)==0 else 2
        random_error+=w*mu[a,b]*(g(a,b)-g(ar,br))**2
assert random_error==2*cond_var, (random_error,2*cond_var)
print('EXACT RANDOM-REPRESENTATIVE IDENTITY: PASS')
print('E_{Z,X} |g(X)-g(Z_cell(X))|^2 = ',random_error)
print('2 E Var(g|cells) = ',2*cond_var)

# Tail random-section identity for f(j,x_1,x_2)=x_j (j in {1,2}).
# Choose F={j,x1}; freeze the tail bit x2 with an independent Y2.
p=(F(2,5),F(3,5))
err=F(0)
conditional_var=F(0)
for j in range(2):
  for x1,x2,y2 in product((0,1),repeat=3):
    prob=p[j]*F(1,8)
    orig=x1 if j==0 else x2
    sec=x1 if j==0 else y2
    err+=prob*(orig-sec)**2
  # For j==1, f is random x2 even after fixing j,x1.
  if j==1:conditional_var+=p[j]*F(1,4)
assert err==2*conditional_var,(err,2*conditional_var)
print('EXACT RANDOM-TAIL-SECTION IDENTITY: PASS')
print('E|g(X)-g(X_F,Y_tail)|^2 =',err,'= 2 E Var(g|X_F)')
with open('random_sections_results.json','w') as f:
    json.dump({'status':'passed','finite_representative_L2_error':str(random_error),
               'twice_conditional_variance':str(2*cond_var),
               'tail_L2_error':str(err), 'twice_tail_conditional_variance':str(2*conditional_var)},f,indent=2)
