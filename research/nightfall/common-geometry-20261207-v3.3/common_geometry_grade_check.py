"""Independent child-first dart controls: full connected deletion and global regular bound.
Enumerate fixed-pairing labeled orientable maps, E<=3, n=1,2,3; all genera.
Run both singular incidence conventions (distinct faces and corner slots),
excluding faces/vertices with no running incidences from type 10.
"""
from itertools import permutations, product
from collections import Counter

def cycles(p):
    un=set(range(len(p))); ans=[]
    while un:
        a=min(un); f=[]
        while a in un:un.remove(a); f.append(a); a=p[a]
        ans.append(f)
    return ans

def connected(s,a):
    todo=[0];seen={0}
    while todo:
        i=todo.pop()
        for j in (s[i],a[i]):
            if j not in seen:seen.add(j);todo.append(j)
    return len(seen)==len(s)

def data(s,a):
    v=cycles(s); f=cycles([s[a[i]] for i in range(len(s))]); at={i:j for j,ff in enumerate(f) for i in ff}
    b={at[i] for i in range(len(a)) if a[i]==i}
    e=[(i,a[i]) for i in range(len(a)) if i<a[i]]
    return v,f,at,b,e

def stats(D,col,slots):
    v,f,at,b,e=D
    def typ(ds):
        ids=[at[i] for i in ds]; ids=ids if slots else set(ids)
        c=[col[i] for i in ids]
        return all(x=='R' for x in c),c.count('S')==1 and 'B' not in c and 'R' in c
    ee=[typ(x) for x in e]; vv=[typ(x) for x in v]
    return col.count('R'),sum(x[0] for x in ee),sum(x[0] for x in vv),sum(x[1] for x in ee),sum(x[1] for x in vv)

def delete(s,a,new):
    # Return child survivors plus parent rotations/pairing in survivor labels.
    v=next(v for v in cycles(s) if new in v)
    s=list(s);a=list(a);dead={new}; kind='corner'
    if len(v)==3:
        d,e=[i for i in v if i!=new]
        if a[d]==d or a[e]==e:
            # contract leaf and move old external leg to attachment dart
            old=d if a[d]==d else e; edge=e if old==d else d
            assert a[edge]!=edge
            p=a[edge];a[p]=p;dead.update([old,edge]);kind='endpoint'
        else:
            assert a[d]!=e
            p,q=a[d],a[e];a[p]=q;a[q]=p;dead.update([d,e]);kind='edge'
    keep=[i for i in range(len(s)) if i not in dead]; ix={d:i for i,d in enumerate(keep)}
    for i in keep:
        while s[i] in dead:s[i]=s[s[i]]
    return tuple(ix[s[i]] for i in keep),tuple(ix[a[i]] for i in keep),keep,kind

def dual_components(D):
    v,f,at,b,e=D; U=set(range(len(f)))-b; adj={i:set() for i in U}
    for i,j in e:
        x,y=at[i],at[j]
        if x in U and y in U:adj[x].add(y);adj[y].add(x)
    c=0
    while U:
        c+=1; stack=[U.pop()]
        while stack:
            i=stack.pop()
            for j in adj[i]&U:U.remove(j);stack.append(j)
    return c

def main():
    ct=Counter()
    for E in (1,2,3):
        for n in (1,2,3):
            m=2*E+n; a=tuple([i^1 for i in range(2*E)]+list(range(2*E,m)))
            for s in permutations(range(m)):
                v=cycles(s);L=E-len(v)+1
                if L<1 or any(len(z)<3 for z in v) or not connected(s,a):continue
                D=data(s,a);v,f,at,b,e=D; g=(L+1-len(f))//2
                assert L+1-len(f)==2*g and g>=0
                col=['B' if j in b else 'R' for j in range(len(f))]
                u,ef,vf,_,_=stats(D,col,True)
                assert u<=L and ef-vf<=L-1
                if g==0 and len(b)==1:assert ef-vf==L-dual_components(D)
                ct['regular_graph_bounds']+=1
                if n==1:continue
                new=m-1; ns,na,keep,kind=delete(s,a,new); ND=data(ns,na)
                nv,nf,nat,nb,ne=ND
                assert connected(ns,na) and all(len(z)>=3 for z in nv)
                assert len(ne)-len(nv)+1==L and len(nf)==len(f)
                # Every old surviving dart is in corresponding face; deleted leaf can
                # move the surviving external mark but cannot remove a face.
                fm={}
                for k,i in enumerate(keep):
                    assert at[i] not in fm or fm[at[i]]==nat[k]
                    fm[at[i]]=nat[k]
                assert len(fm)==len(f)==len(set(fm.values()))
                solitary=sum(at[i]==at[new] for i in range(2*E,m))==1
                assert set(fm[j] for j in b if not solitary or j!=at[new])==nb
                assert kind!='endpoint' or not solitary
                ct[kind+'_deletions']+=1
                if solitary:ct['singleton_face_deletions']+=1
                un=[j for j in range(len(f)) if j not in b]
                for bits in product((0,1),repeat=len(un)):
                    c=col.copy()
                    for j,bit in zip(un,bits):
                        if bit:c[j]='S'
                    nc=['?']*len(nf)
                    for j,k in fm.items():nc[k]=c[j]
                    for slots in (True,False):
                        old=stats(D,c,slots); now=stats(ND,nc,slots)
                        assert old==now,(s,a,kind,c,old,now)
                        ct['count_invariance_checks']+=1
                        if solitary:
                            rc=nc.copy();rc[fm[at[new]]]='S'; after=stats(ND,rc,slots)
                            assert after[:3]==old[:3] and after[3]-after[4]>=old[3]-old[4]
                            ct['singleton_recolor_checks']+=1
    print(dict(ct))
if __name__=='__main__':main()
