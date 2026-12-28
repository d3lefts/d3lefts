from forms import *
def orderkeys(d,w,deg=40):
 return sorted([x for x in allkeys(d,w) if len(x[1])<=deg],key=lambda ip:(-len(ip[1]),tuple(-x for x in ip[1]),ip[0]))
def data(d,w,deg=40):
 K=orderkeys(d,w,deg)
 path='../tmp/'+('r'+str(w) if d==5 else f'm6_{w}_{deg}.out')
 return {(K[int(a)],int(b)):int(c) for a,b,c in map(str.split,open(path))}
if __name__=='__main__':
 for w in [6,5,4]:
  Y=data(5,w)
  if not Y:continue
  print(w,len(Y),max(len(k) for ((i,k),a) in Y),[(m,max(abs(((x*m+500001)%1000003)-500001)for x in Y.values()))for m in [12,24,48,120,240]])
  for A in [0,1,2,3,4,5,6]:
   P=[(i,k) for ((i,k),a) in Y if i.count(6)==A]
   if P: print('n6',A,'deg',max(map(lambda z:len(z[1]),P)), 'n',len(P))
