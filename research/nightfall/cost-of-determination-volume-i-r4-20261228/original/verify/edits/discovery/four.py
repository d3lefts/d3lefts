from wedge import *
from collections import defaultdict
n=10
def acc(w,v,t=1,y=()):
 for j,a in v.items():
  k=tuple(sorted(j+y))
  w[k]=w.get(k,0)+a*t
  if not w[k]:del w[k]
def power(m):
 if m<10:return [(m,(),1)]
 return [(j,(j,),-1) for j in range(10)] if m==10 else [(j+1,(j,),-1)for j in range(9)]+[(j,(9,j),1)for j in range(10)]
terms=[(2,3,0,0,1),(1,3,1,0,-1),(1,3,0,1,-1),(0,3,1,1,1),(1,2,2,0,1),(1,2,0,2,1),(1,2,1,1,1),(0,2,2,1,-1),(0,2,1,2,-1),(0,1,2,2,1)]
def sol():
 rows,H=make([0]*10+[1]);zz=defaultdict(list)
 for s,i,j in rows:zz[2*s+i+j+5].append((s,i,j))
 om={}
 for w in range(6,31):
  B={}
  def ins(r,q):
   while r:
    j=min(r)
    if j not in B:
     z=Fraction(1,r[j]);B[j]=({i:t*z for i,t in r.items()},{i:t*z for i,t in q.items()})
     return
    c,d=B[j];x=-r[j];acc(r,c,x);acc(q,d,x)
   if q:print('inconsistent',w,len(q));raise AssertionError(q)
  for s,i,j in zz[w]:
   q={}
   for a,b,k,l,t in terms:
    for x,h,c in power(i+k):
     for y,m,d in power(j+l):
      v=(s+a,s+b,x,y)
      if (h or m) and len(set(v))==4:acc(q,om.get(tuple(sorted(v)),{}),-t*c*d*sign(v),h+m)
   ins(rows[s,i,j].copy(),q)
  if w==12:ins(H.copy(),{():1})
  for k,(r,q) in sorted(B.items(),reverse=True):
   for l,t in r.items():
    if l!=k:acc(q,om.get(l,{}),-t)
   if q:om[k]=q
  print(w,len(B),len(om),sum(len(v)for v in om.values()))
 return om
if __name__=='__main__':sol()
