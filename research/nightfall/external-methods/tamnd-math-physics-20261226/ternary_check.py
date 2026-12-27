"""Exact finite check for the Math2 ternary Sheffer example.
Independently generates the entire unary clone and reconstructs every binary truth table.
"""
from itertools import product
D=(0,1,2)
def w(x,y):return (max(x,y)+1)%3
def uw(f,g):return tuple(w(a,b) for a,b in zip(f,g))
forms={D:'x'};rounds=[len(forms)]
while True:
 old=list(forms)
 for f in old:
  for g in old:
   h=uw(f,g)
   if h not in forms:forms[h]=f'w({forms[f]},{forms[g]})'
 rounds.append(len(forms))
 if len(forms)==len(old):break
assert set(forms)==set(product(D,repeat=3))
# Independent max/min construction: two successors undo w's one step.
def succ(x):return w(x,x)
def vmax(x,y):return succ(succ(w(x,y)))
rev=(2,1,0);assert rev in forms
vmin=lambda x,y:rev[vmax(rev[x],rev[y])]
assert all(vmax(x,y)==max(x,y) and vmin(x,y)==min(x,y) for x,y in product(D,repeat=2))
# A function of any arity: max over cells of min of unary indicator-valued terms.
# For value f(cell)=v, use d_{a,v}(x)=v if x=a else 0, each of which is a unary clone element.
cells=list(product(D,repeat=2));checks=0
for truth in product(D,repeat=9):
 masks=[(tuple(v if x==a else 0 for x in D),tuple(v if y==b else 0 for y in D)) for (a,b),v in zip(cells,truth)]
 assert all(p in forms and q in forms for p,q in masks)
 for (x,y),target in zip(cells,truth):
  val=0
  for p,q in masks:val=vmax(val,vmin(p[x],q[y]))
  assert val==target;checks+=1
print('Unary closure round sizes:',rounds)
print('Constant 0 term:',forms[(0,0,0)])
print('Order reversal term:',forms[rev])
print('PASS:',len(forms),'unary functions;',3**9,'binary functions,',checks,'truth-table entries')
print('General arity constructive proof: max over cells of min of corresponding unary selectors.')
