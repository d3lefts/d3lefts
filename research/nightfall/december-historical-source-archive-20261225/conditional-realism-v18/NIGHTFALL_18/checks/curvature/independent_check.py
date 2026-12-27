# Separate standard-library construction using Fraction and Gauss-Jordan.
from fractions import Fraction as F
from itertools import combinations
p=[(0,1),(0,2),(0,3),(2,3),(3,1),(1,2)]
slots=[(i,j) for i in range(6) for j in range(i,6) if (i,j)!=(2,5)]
u=[F(1),F(0),F(0),F(0)]; a=[[F(i==j) for i in range(4)] for j in (1,2,3)]
def add(x,y):return [a+b for a,b in zip(x,y)]
def mul(c,x):return [c*a for a in x]
def wedge(x,y):return [x[i]*y[j]-x[j]*y[i] for i,j in p]
def basis(i,j):
 t=[[F(0) for _ in range(6)] for _ in range(6)];t[i][j]=t[j][i]=F(1)
 t[2][5]=t[5][2]=-t[0][3]-t[1][4];return t
def rval(T,x,y,z,w):
 v,q=wedge(x,y),wedge(z,w);return sum(v[i]*T[i][j]*q[j] for i in range(6) for j in range(6))
def obs(T,v,n):
 k=add(v,n);ric=sum(s*rval(T,x,k,x,k) for x,s in zip([u]+a,[-1,1,1,1]));return F(2,3)*rval(T,v,n,v,n)-ric/6
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),(F(3,5),F(4,5),0),(F(3,5),0,F(4,5)),(0,F(3,5),F(4,5))]
choices=[(-1,range(9)),(0,[0,2,3,4,6,7,8]),(1,[0,2,4,7])]
rows=[]
for axis, ids in choices:
 v=u if axis==-1 else add(mul(F(5,4),u),mul(F(3,4),a[axis]))
 es=[x if i!=axis else add(mul(F(3,4),u),mul(F(5,4),x)) for i,x in enumerate(a)]
 for j in ids:
  n=[sum(F(D[j][i])*es[i][k] for i in range(3)) for k in range(4)]
  rows.append([obs(basis(*slot),v,n) for slot in slots])
def inverse(A):
 n=len(A);T=[list(row)+[F(i==j) for j in range(n)] for i,row in enumerate(A)];det=F(1)
 for j in range(n):
  i=next(i for i in range(j,n) if T[i][j]);
  if i!=j:T[j],T[i]=T[i],T[j];det=-det
  z=T[j][j];det*=z;T[j]=[v/z for v in T[j]]
  for i in range(n):
   if i!=j:
    z=T[i][j];T[i]=[x-z*y for x,y in zip(T[i],T[j])]
 return det,max(sum(abs(x) for x in row[n:]) for row in T)
assert inverse(rows)==(F(-1536,48828125),F(155,4))
mean=[sum(row[i] for row in rows[:6])/6 for i in range(20)]
positive=[[F(5,14)*x+F(9,14)*m for x,m in zip(row,mean)] for row in rows]
assert inverse(positive)==(F(-1171875,11672468669822098432),F(217,2))
print('Separate Fraction construction and elimination: both exact determinants and inverse norms PASS')
