from itertools import combinations,permutations,product
from fractions import Fraction
import sys, math
def sign(l):return (-1)**sum(a>b for a,b in combinations(l,2))
def add(r,l,t):
 if len(set(l))<4 or not t:return
 k=tuple(sorted(l))
 r[k]=r.get(k,0)+sign(l)*t
 if r[k]==0:del r[k]
def make(g):
 n=len(g)-1
 mon=[{i:1} for i in range(n)]
 for i in range(2):
  z=mon[-1].get(n-1,0)
  mon.append({i:a for i in range(n) if (a:=mon[-1].get(i-1,0)-g[i]*z)})
 rows={}
 terms=[(2,3,0,0,1),(1,3,1,0,-1),(1,3,0,1,-1),(0,3,1,1,1),(1,2,2,0,1),(1,2,0,2,1),(1,2,1,1,1),(0,2,2,1,-1),(0,2,1,2,-1),(0,1,2,2,1)]
 for i,j in combinations(range(n),2):
  for s in range(4):
   r={}
   for a,b,k,l,t in terms:
    for x,c in mon[i+k].items():
     for y,d in mon[j+l].items():add(r,[a+s,b+s,x,y],t*c*d)
   rows[s,i,j]=r
 r={}
 for h in permutations(range(4)):add(r,[h[i]+i for i in range(4)],sign(h))
 return rows,r
def gauss(basis,r,key=lambda x:x):
 r=r.copy()
 while r:
  k=min(r,key=key)
  if k not in basis:
   basis[k]={i:v/Fraction(r[k]) for i,v in r.items()}
   return True
  a=r[k]
  for i,v in basis[k].items():
   r[i]=r.get(i,0)-a*v
   if not r[i]:del r[i]
 return False
def grid(X):
 g=[1]
 for t in X:g=[a-b*t for a,b in zip([0]+g,g+[0])]
 return g
if __name__=='__main__':
 for g in [[0]*10+[1], [1]+[0]*9+[1],grid(range(1,11)),grid(range(10)),grid(range(1,10)),grid(range(1,12))]:
  rows,H=make(g);B={}
  for k,r in rows.items():
   if k[2]<len(g)-3:gauss(B,r)
  print(g[:2],len(rows),len(B),len(H),end=' ')
  for k,r in rows.items():gauss(B,r)
  print(len(B),gauss(B,H))
  if len(g)==11 and g[0]==g[1]==0:
   for a in range(6,31):
    print(a,sum(sum(v)==a for v in combinations(range(10),4)),sum(sum(v)==a for v in B),end=' | ')
   print()
