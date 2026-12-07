"""Exact author-side bridge-removal checks in both type-10 conventions."""
from common_geometry_grade_check import cycles, data, stats, connected
from itertools import permutations,product
from collections import Counter
from random import Random

def conn_without(s,a,b):
 seen={0}; todo=[0]; c=a[b]
 while todo:
  i=todo.pop()
  for j in (s[i],i if i in (b,c) else a[i]):
   if j not in seen:seen.add(j);todo.append(j)
 return len(seen)==len(s)
def bridge_set(s,a):return {i for i in range(len(a)) if i<a[i] and not conn_without(s,a,i)}
def surgery(s,a,b,col):
 old_bridges=len(bridge_set(s,a))
 D=data(s,a);vs,fs,at,B,es=D;c=a[b];v=next(v for v in vs if b in v);u=next(v for v in vs if c in v)
 assert v!=u and at[b]==at[c]
 s=list(s);a=list(a); dead=set();kind='contract'
 if col[at[b]]!='R':
  wb=next(i for i in v if s[i]==b);wc=next(i for i in u if s[i]==c)
  s[wb],s[wc]=s[c],s[b];dead={b,c}
 else:
  # Orient to a terminal block with no other bridges or marks at donor vertex.
  e=s[b];t=s[e];w=next(i for i in u if s[i]==c)
  if a[e]==e or not conn_without(s,a,e) or col[at[t]]=='B':return None
  s[w],s[e],s[b]=e,c,t;kind='slide'
  if len(v)==3:
   # suppress bivalent donor; b and t are paired to distinct external darts
   assert a[t]!=t and a[t]!=b
   s0=a[b];s1=a[t];a[s0]=s1;a[s1]=s0;dead={b,t};kind='slide_suppress'
 keep=[i for i in range(len(s)) if i not in dead];ix={i:k for k,i in enumerate(keep)}
 ns=tuple(ix[s[i]] for i in keep);na=tuple(ix[a[i]] for i in keep)
 ND=data(ns,na);nv,nf,nat,nb,ne=ND
 # face assignment via unchanged darts; slide changes at[c], not other darts
 fm={}
 for i in keep:
  if kind.startswith('slide') and i==c:
   j=at[t]; assert j not in fm or fm[j]==nat[ix[i]]; fm[j]=nat[ix[i]]; continue
  assert at[i] not in fm or fm[at[i]]==nat[ix[i]]
  fm[at[i]]=nat[ix[i]]
 assert len(fm)==len(fs)==len(set(fm.values()))
 nc=['?']*len(nf)
 for i,j in fm.items():nc[j]=col[i]
 assert connected(ns,na) and all(len(v)>=3 for v in nv) and len(ne)-len(nv)==len(es)-len(vs)
 assert len(bridge_set(ns,na))<old_bridges
 for slots in (True,False):
  R,ef,vf,et,vt=stats(D,col,slots);R2,ef2,vf2,et2,vt2=stats(ND,nc,slots)
  assert R==R2 and (et2-vt2)-(et-vt)>=0 and (ef2-vf2+et2-vt2)-(ef-vf+et-vt)>=0,(kind,D,col,stats(D,col,slots),stats(ND,nc,slots))
 return kind
def audit(s,a,ct):
 E=sum(i<j for i,j in enumerate(a));vs=cycles(s)
 if E-len(vs)+1<1 or any(len(v)<3 for v in vs) or not connected(s,a):return
 D=data(s,a);vs,fs,at,B,es=D
 if len(B)!=1:return
 bs=bridge_set(s,a)
 if not bs:return
 un=[i for i in range(len(fs)) if i not in B]
 for bits in product('RS',repeat=len(un)):
  col=['B']*len(fs)
  for i,k in zip(un,bits):col[i]=k
  ct['bridge_strata']+=1; successful=False
  for b in bs:
   for bb in (b,a[b]):
    v=next(v for v in vs if bb in v)
    if col[at[b]]=='R' and any(a[i]==i or (i!=bb and min(i,a[i]) in bs) for i in v):continue
    k=surgery(s,a,bb,col)
    if k:ct[k]+=1;successful=True
  assert successful,(s,a,col)

def main():
 ct=Counter()
 for E in range(1,4):
  for n in (1,2,3):
   m=2*E+n;a=tuple([i^1 for i in range(2*E)]+list(range(2*E,m)))
   for s in permutations(range(m)):audit(s,a,ct)
 print('exhaustive:',dict(ct),flush=True)
 rng=Random(20261207);ct=Counter()
 for _ in range(3000):
  E=rng.randint(4,8);n=rng.randint(1,3);m=2*E+n
  a=tuple([i^1 for i in range(2*E)]+list(range(2*E,m)))
  s=list(range(m));rng.shuffle(s);audit(tuple(s),a,ct)
 print('seeded:',dict(ct),flush=True)
if __name__=='__main__':main()
