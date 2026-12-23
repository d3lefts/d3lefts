#!/usr/bin/env python3
"""Exact supplementary falsification controls for Structure of Observation v1.1.
No third-party packages. Certificate directly checks the signed incidence relation.
Run v1 checker separately for all unchanged v1 statements.
"""
from itertools import product, permutations
from collections import Counter
from math import prod

CERT = [('00000',1),('01342',-1),('11352',2),('02420',1),('03763',-1),
        ('14324',-1),('24143',2),('24152',-1),('25153',-1),('43250',1),
        ('52250',-1),('41432',-1),('77140',-1),('57164',1),('75732',1)]
def decode(x): return (x>>2,(x>>1)&1,x&1)
def mul8(x,y):
    a,b,c=decode(x); d,e,f=decode(y)
    return ((a^d)<<2)|((b^e)<<1)|(c^f^(a&e))
M=[[mul8(x,y) for y in range(8)] for x in range(8)]
def mul(x,y):return tuple(M[a][b] for a,b in zip(x,y))
def allowed(g):
    a,b,c=zip(*(decode(x) for x in g))
    return all(b[i]==(a[(i-1)%5]^a[(i+1)%5]) for i in range(5))
def in_J(g):
    a,b,c=zip(*(decode(x) for x in g))
    return allowed(g) and (sum(c)%2==sum(a[i]*a[(i+1)%5] for i in range(5))%2)

def phase_witness():
    e=(0,)*5; z=(1,0,0,0,0)
    ambient=list(product(range(8),repeat=5)); J={g for g in ambient if in_J(g)}
    assert len(J)==512 and z not in J and e in J
    assert all(mul(z,g)==mul(g,z) for g in ambient)
    for x in J:
        for y in J: assert mul(x,y) in J
    assert any(mul(x,y)!=mul(y,x) for x in J for y in J)
    assert len({g[i] for g in J for i in range(5)})==8
    zJ={mul(z,j) for j in J}
    assert J.isdisjoint(zJ) and J|zJ=={g for g in ambient if allowed(g)}
    rows=[(tuple(map(int,w)),m) for w,m in CERT]
    assert sum(m for _,m in rows)==1 and all(j in J for j,_ in rows)
    # Independently check every one of the 40 signed marginal counts.
    for i in range(5):
        for k in range(8):
            assert sum(m for j,m in rows if j[i]==k)==int(z[i]==k)
    print('Five-party group: 32768 cells, subgroup size 512, all 262144 products closed, central translate 512, 40 signed incidence coordinates exact.')
    print('Witness: 15 signed terms, coefficient L1 norm',sum(abs(m) for _,m in rows),'; two-coset closure size 1024.')

def quotient_checks():
    def family(G,mul,e):
        def close(S):
            S=set(S)|{e}
            while True:
                T=S|{mul(a,b) for a in S for b in S}
                if T==S:return frozenset(S)
                S=T
        F={frozenset({e})};pending=list(F)
        while pending:
            H=pending.pop()
            for a in G:
                if a not in H:
                    K=close(set(H)|{a})
                    if K not in F:F.add(K);pending.append(K)
        return F
    def audit(groups,operations,identity):
        m=len(groups);G=list(product(*groups)); e=identity
        def mult(x,y):return tuple(f(a,b) for f,a,b in zip(operations,x,y))
        inv={g:next(h for h in G if mult(g,h)==e) for g in G}
        subs=family(G,mult,e); nnormal=nab=0; ncut=0
        for J in subs:
            H=[{j[i] for j in J} for i in range(m)]
            P=[{j[i] for j in J if all(j[k]==e[k] for k in range(m) if k!=i)} for i in range(m)]
            PJ=set(product(*P)); assert PJ<=J
            assert all(mult(mult(j,p),inv[j]) in PJ for j in J for p in PJ)
            Q=[]; maps=[]; qt=[]
            for i,(Hi,Pi,f) in enumerate(zip(H,P,operations)):
                quotient=sorted({tuple(sorted(f(h,p) for p in Pi)) for h in Hi});qmap={h:k for k,cl in enumerate(quotient) for h in cl}
                assert set(qmap)==Hi
                for h in Hi:
                    assert {f(h,p) for p in Pi}=={f(p,h) for p in Pi}
                op=[[qmap[f(a[0],b[0])] for b in quotient] for a in quotient]; Q.append(range(len(quotient)));maps.append(qmap);qt.append(op)
            Jbar={tuple(mp[g] for mp,g in zip(maps,j)) for j in J}
            assert len(Jbar)*len(PJ)==len(J)
            for i in range(m):assert {j[i] for j in Jbar}==set(Q[i])
            ebar=tuple(mp[g] for mp,g in zip(maps,e))
            assert all(sum(x!=y for x,y in zip(j,ebar))!=1 for j in Jbar)
            # Every joint quotient label lifts to exactly the full product of private cosets.
            assert set(Counter(tuple(mp[g] for mp,g in zip(maps,j)) for j in J).values())=={len(PJ)}
            assert prod(len(H_i) for H_i in H)*len(Jbar)==prod(len(q) for q in Q)*len(J)
            Hprod=list(product(*H)); normal=all(mult(mult(h,j),inv[h]) in J for h in Hprod for j in J)
            ab=all(t[i][j]==t[j][i] for t in qt for i in range(len(t)) for j in range(len(t)))
            assert not normal or ab
            nnormal+=normal;nab+=ab
            if m==2:
                # For each outside occupied cell there is an exact pair of opposite local signs.
                idxA={};idxB={}
                for k,j in enumerate(Jbar):
                    assert j[0] not in idxA and j[1] not in idxB
                    idxA[j[0]]=k;idxB[j[1]]=k
                for g in Hprod:
                    q=tuple(mp[x] for mp,x in zip(maps,g));assert (g in J)==(idxA[q[0]]==idxB[q[1]])
                ncut+=1
        return len(subs),nnormal,nab,ncut
    S3=list(permutations(range(3)))
    compose=lambda x,y:tuple(x[y[i]] for i in range(3))
    plus=lambda x,y:(x+y)%2
    r=audit([S3,range(2)],[compose,plus],((0,1,2),0))
    assert r[0]==16
    s=audit([range(2),range(4),range(2)],[plus,lambda x,y:(x+y)%4,plus],(0,0,0));assert s[0]==27 and s[1]==s[2]==27
    print('Quotient checks (subgroups, normal in projection product, abelian effective quotients, bipartite phase separation):',r,s)
if __name__=='__main__':
    phase_witness();quotient_checks();print('PASS')
