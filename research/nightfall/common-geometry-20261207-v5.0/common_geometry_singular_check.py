"""Exhaustive small ribbon-map controls for singular power-counting invariance.
Run: python common_geometry_singular_check.py
Fixed pairing, all cyclic vertex permutations, 1 or 2 marked legs, <=3 internal edges.
No claim that enumeration proves the all-loop theorem or checks amplitude bounds.
"""
from itertools import permutations, combinations
from collections import Counter


def cycles(p):
    unseen=set(range(len(p))); out=[]
    while unseen:
        x=min(unseen); c=[]
        while x in unseen:
            unseen.remove(x); c.append(x); x=p[x]
        out.append(tuple(c))
    return out


def connected(s,a,removed=None):
    seen={0}; stack=[0]
    while stack:
        x=stack.pop()
        for y in (s[x], a[x] if removed is None or x not in removed else x):
            if y not in seen: seen.add(y); stack.append(y)
    return len(seen)==len(s)


def faces(s,a):
    f=cycles(tuple(s[a[i]] for i in range(len(s))))
    return f,{x:i for i,c in enumerate(f) for x in c}


def counts(s,a,colors):
    f,at=faces(s,a)
    def typ(ds):
        fs={at[x] for x in ds}; cs=[colors[j] for j in fs]
        return (all(c=='R' for c in cs),cs.count('S')==1 and 'B' not in cs and 'R' in cs)
    es=[typ((i,a[i])) for i in range(len(a)) if i<a[i]]
    vs=[typ(c) for c in cycles(s)]
    return (colors.count('R'),sum(x[0] for x in es),sum(x[0] for x in vs),sum(x[1] for x in es),sum(x[1] for x in vs))


def corner(s,a,d):
    k=len(s); t=list(s)+[s[d]]; t[d]=k
    return tuple(t),a+(k,)


def subdivide(s,a,b):
    # The new external dart belongs to the face of b.
    k=len(s); d=a[b]; t=list(a)+[d,b,k+2]; t[d]=k; t[b]=k+1
    return s+(k+1,k+2,k),tuple(t)


def main():
    totals=Counter()
    for e in range(1,4):
        for n in (1,2):
            k=2*e+n; a=tuple([i^1 for i in range(2*e)]+list(range(2*e,k)))
            for s in permutations(range(k)):
                v=cycles(s)
                if any(len(c)<3 for c in v) or not connected(s,a): continue
                l=e-len(v)+1
                if l<1 or any(not connected(s,a,{i,i+1}) for i in range(0,2*e,2)): continue
                f,at=faces(s,a)
                if len(f)!=l+1 or len({at[i] for i in range(2*e,k)})!=1: continue
                b=at[2*e]; internal=[i for i in range(len(f)) if i!=b]
                totals['parent_maps']+=1
                moves=[('corner',corner(s,a,d)) for d in range(k) if at[a[d]]==b]
                moves += [('edge',subdivide(s,a,d)) for d in range(2*e) if at[d]==b]
                for move,(t,aa) in moves:
                    ff,att=faces(t,aa)
                    assert len(ff)==len(f)
                    mapping={j:att[c[0]] for j,c in enumerate(f)}
                    assert len(set(mapping.values()))==len(f)
                    assert all(att[x]==mapping[j] for j,c in enumerate(f) for x in c)
                    assert att[len(t)-1]==mapping[b]
                    for mask in range(1<<len(internal)):
                        col=['R']*len(f);col[b]='B'
                        for j,x in enumerate(internal):
                            if mask>>j&1: col[x]='S'
                        cc=['?']*len(ff)
                        for j,jj in mapping.items(): cc[jj]=col[j]
                        assert counts(s,a,col)==counts(t,aa,cc),(s,a,col,move,t,aa,cc)
                        totals[move+'_strata']+=1
                        totals['nonempty_singular_strata']+=bool(mask)
    print(dict(totals))

if __name__=='__main__': main()
