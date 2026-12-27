from itertools import permutations
import numpy as np, sys
p,j=map(int,sys.argv[1:]);h=(1+j)*pow(2,-1,p)%p;k=(1-j)*pow(2,-1,p)%p;z=(-3+4*j)*pow(5,-1,p)%p
assert j*j%p==p-1
A=np.array([[h,k,0,0],[k,h,0,0],[0,0,z,0],[0,0,0,0]],dtype='int64')
def emb(i,b):
 t=[i,b,3-i-b];s=np.arange(8).reshape(2,2,2).transpose(t).ravel();return np.kron(A,np.eye(2,dtype='int64'))[np.argsort(s)][:,np.argsort(s)]
G={str(i+1)+str(b+1):emb(i,b) for i,b in permutations(range(3),2)}
def rref(x):
 n=0
 for i in range(8):
  if n==len(x):break
  il=np.flatnonzero(x[n:,i])
  if not len(il):continue
  row=(x[il[0]+n]*pow(int(x[il[0]+n,i]),-1,p))%p
  x[il[0]+n]=x[n];x=(x-x[:,i:i+1]*row)%p;x[n]=row;n+=1
 return x[:n]
def enum(gs):
 x={'':np.eye(8,dtype='int64')}
 seen=set()
 yield x
 for depth in range(1,8):
  y={}
  for path,b in x.items():
   for key,a in gs.items():
    v=rref((b@a)%p)
    t=v.tobytes()
    if t in seen:continue
    seen.add(t);y[path+' '+key]=v
  yield y
  x=y
front=[];back=[]
for f,g in zip(enum({k:M.T for k,M in G.items()}),enum(G)):
 front.append(f);back.append(g)
 print(len(front)-1,len(f),len(g),min(map(len,f.values())),min(map(len,g.values())),flush=True)
 L=len(front)-1
 for n in [L*2-1,2*L]:
  if n<0:continue
  for r in range(9):
   w=[(s,t) for s,t in front[n//2].items() if len(t)==r]
   if not w:continue
   for v in range(9-r):
    u=[(s,t) for s,t in back[(n+1)//2].items() if len(t)==v]
    if not u:continue
    if not r or not v: print(n, w[0][0],u[0][0]);quit()
    N=np.array([a[1] for a in u]).transpose(2,0,1).reshape(8,-1)
    for s,t in w:
     ok=np.flatnonzero(np.all((t@N).reshape(r,len(u),v)%p==0,axis=(0,2)))
     if len(ok):
      print(n,s,' '.join(u[ok[0]][0].split()[::-1]));quit()
  print(n,'lower ok',flush=True)

