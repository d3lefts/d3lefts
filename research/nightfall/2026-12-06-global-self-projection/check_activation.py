#!/usr/bin/env python3
"""Fresh author-side falsification controls, independent algorithms.
Finite truth tables/partition enumeration versus row-space closure; no proof by sampling.
Run: python3 -I check_activation.py (stdlib only).
"""
from itertools import product
from random import Random
from fractions import Fraction as F
from math import log2
RNG=Random(20261206)

def canonical(xs):
    d={}; return tuple(d.setdefault(x,len(d)) for x in xs)
def partition_patterns(n):
    if n==0: yield (); return
    for p in partition_patterns(n-1):
        for x in range(max(p,default=-1)+2): yield p+(x,)
def trace_partition(states,outputs,modes):
    # Moore-machine minimization by full-state signatures, no local closure.
    lab=canonical(outputs)
    while True:
        new=canonical((lab[j],tuple(lab[M[j]] for M in modes)) for j in range(len(states)))
        if new==lab:return lab
        lab=new

def reset_check(sizes,modes,record_mask):
    states=list(product(*(range(n) for n in sizes))); idx={x:i for i,x in enumerate(states)}
    out=[tuple(x[i] for i in record_mask) for x in states]
    # enumerate all local partition tuples, test strong closure on complete domain
    feasible=[]
    for ps in product(*(list(partition_patterns(n)) for n in sizes)):
        lab=canonical(tuple(p[x] for p,x in zip(ps,s)) for s in states)
        seen={};ok=True
        for k,l in enumerate(lab):
            sig=(out[k],tuple(lab[m[k]] for m in modes))
            if l in seen and seen[l]!=sig:ok=False;break
            seen[l]=sig
        if ok:feasible.append(lab)
    low=min(len(set(l)) for l in feasible); opts=[l for l in feasible if len(set(l))==low]
    assert len(set(opts))==1
    resets=[]
    for i in range(len(sizes)):
        for base in states:
            resets.append(tuple(idx[base[:i]+(x[i],)+base[i+1:]] for x in states))
    active=trace_partition(states,out,modes+resets)
    assert active==opts[0]
    passive=trace_partition(states,out,modes)
    assert len(set(active))>=len(set(passive))
    return low>len(set(passive))

def check_resets():
    total=gaps=0
    for mode in product(range(4),repeat=4):
        for mask in [(),(0,),(1,),(0,1)]:
            gaps+=reset_check((2,2),[mode],mask);total+=1
    for sizes,count in [((2,2,2),256),((3,3),128)]:
        n=1
        for s in sizes:n*=s
        for _ in range(count):
            modes=[tuple(RNG.randrange(n) for _ in range(n)) for _ in range(1+RNG.randrange(2))]
            mask=tuple(i for i in range(len(sizes)) if RNG.randrange(2))
            gaps+=reset_check(sizes,modes,mask);total+=1
    print(f'nonlinear deterministic context intervention: {total} exhaustive-partition comparisons; {gaps} strict activation cases')

def row_times(r,A,q):return tuple(sum(r[i]*A[i][j] for i in range(len(r)))%q for j in range(len(r)))
def mat_state(A,x,q):return tuple(sum(a*b for a,b in zip(r,x))%q for r in A)
def dot(r,x,q):return sum(a*b for a,b in zip(r,x))%q
def rank_basis(rows,q,n):
    # modular Gaussian elimination; return reduced basis
    b={}
    for r in rows:
        v=list(r)
        for j,u in sorted(b.items()):
            t=v[j]
            if t:v=[(x-t*y)%q for x,y in zip(v,u)]
        p=next((i for i,x in enumerate(v) if x),None)
        if p is not None:
            v=[x*pow(v[p],-1,q)%q for x in v];b[p]=v
    return tuple(tuple(v) for _,v in sorted(b.items()))
def restrict(r,g):return tuple(v if j in g else 0 for j,v in enumerate(r))
def group_closure(C,modes,groups,q,n):
    # use exhaustive span of local subspaces, not global switched refinement
    V=[set(restrict(c,g) for c in C)|{(0,)*n} for g in groups]
    def span(S):
        B=rank_basis(S,q,n)
        return {tuple(sum(a*r[j] for a,r in zip(coeff,B))%q for j in range(n)) for coeff in product(range(q),repeat=len(B))}
    V=[span(S) for S in V]
    while True:
        new=[span(V[j]|{restrict(row_times(r,A,q),g) for A in modes for U in V for r in U}) for j,g in enumerate(groups)]
        if new==V:return [rank_basis(S,q,n) for S in V]
        V=new

def experiment_basis(C,modes,q,n):
    # retain *actual* word rows and sequences (row propagation backwards)
    B=[]; words=[]
    pending=[(c,c,()) for c in C]
    j=0
    while j<len(pending):
        r,c,w=pending[j];j+=1
        if len(rank_basis(B+[r],q,n))==len(B):continue
        B.append(r);words.append((r,c,w))
        pending.extend((row_times(r,A,q),c,(i,)+w) for i,A in enumerate(modes))
    return words

def check_linear():
    cases=words_test=states_test=rev=0
    for q,counts in [(2,128),(3,96),(5,40)]:
        for case in range(counts):
            dims=(1,2,1) if case%3==0 else (1,1,1)
            n=sum(dims);r=len(dims);owners=tuple(i for i,d in enumerate(dims) for _ in range(d))
            # alternate arbitrary and invertible base dynamics
            A=[]
            for _ in range(1+case%2):
                while True:
                    mat=tuple(tuple(RNG.randrange(q) for _ in range(n)) for _ in range(n))
                    if case%2==0 or len(rank_basis(mat,q,n))==n:break
                A.append(mat)
            C=[]
            for i in range(r):
                for _ in range(RNG.randrange(3)):
                    C.append(tuple(RNG.randrange(q) if owner==i else 0 for owner in owners))
            b=case%3
            scalars=range(1,q) if q>2 and case%2 else range(q)
            sig=tuple(tuple(RNG.choice(scalars) for _ in range(b)) for _ in range(r))
            ds=[tuple(tuple(sig[owners[i]][a] if i==j else 0 for j in range(n)) for i in range(n)) for a in range(b)]
            groups=[{j for j,owner in enumerate(owners) if sig[owner]==g} for g in dict.fromkeys(sig)]
            V=group_closure(C,A,groups,q,n);flat=[row for B in V for row in B]
            states=list(product(range(q),repeat=n));idx={x:i for i,x in enumerate(states)}
            modes=A+ds; mode_tables=[tuple(idx[mat_state(M,x,q)] for x in states) for M in modes]
            rec=[tuple(dot(c,x,q) for c in C) for x in states]
            observed=trace_partition(states,rec,mode_tables)
            predicted=canonical(tuple(dot(row,x,q) for row in flat) for x in states)
            assert observed==predicted
            words=experiment_basis(C,modes,q,n)
            assert len(words)==len(flat)
            assert len(rank_basis([r for r,_,_ in words]+flat,q,n))==len(flat)
            for row,c,word in words:
                assert len(word)<=n
                for x in states:
                    z=x
                    for i in word:z=mat_state(modes[i],z,q)
                    assert dot(c,z,q)==dot(row,x,q);states_test+=1
                words_test+=1
            for i in range(r):
                g={j for j,o in enumerate(owners) if o==i}
                assert len(rank_basis([restrict(row,g) for row,_,_ in words],q,n))==len(rank_basis([restrict(row,g) for row in flat],q,n))
            if q>2 and case%2:
                assert all(len(rank_basis(M,q,n))==n for M in modes);rev+=1
            cases+=1
    print(f'linear scalar signatures: {cases} full-state trace comparisons ({rev} entirely reversible); {words_test} actual basis experiment words, {states_test} forward evaluations')

def check_rectangle():
    cases=defects=0
    for f in product(range(2),repeat=8):
        X=list(product(range(2),repeat=3));ix={x:i for i,x in enumerate(X)}
        # compute contextual labels for every variable; Boolean either merged or distinct
        retained=[i for i in range(3) if any(f[ix[x]]!=f[ix[x[:i]+(1-x[i],)+x[i+1:]]] for x in X)]
        Z={tuple(x[i] for i in retained):f[ix[x]] for x in X}
        assert all(Z[tuple(x[i] for i in retained)]==f[ix[x]] for x in X)
        for y in set(Z.values()):
            pts=[z for z in Z if Z[z]==y]
            pair=any(sum(a!=b for a,b in zip(z,w))==1 for z in pts for w in pts)
            rect=False
            for axes in product(*([(0,),(1,),(0,1)] for _ in retained)):
                rectpts=set(product(*axes))
                if len(rectpts)>1 and rectpts.issubset(pts):rect=True
            assert pair==rect
            if pair: defects+=1
            cases+=1
    for n in range(1,41):
        s=F(1,2**n);p0=s/(1+s);pa=(1-s)/(1+s);pb=p0
        wa=pa/(1-p0);wb=pb/(1-p0)
        assert wa+wb==1 and wa*p0+wb*p0==p0 and wa*(1-p0)==pa and wb*(1-p0)==pb
        assert pb/(1-p0)==s and (1+s)/2*(1-p0)==F(1,2)
        assert p0+pa+pb==1
    print(f'nonlinear rectangle criterion: {cases} Boolean fibers, {defects} nonsingleton-rectangle fibers; 40 exact rational gate mixtures')

def check_random_access():
    # small classical exhaustive encoders; Fano is analytical, numerical sanity only
    c=0
    for n,L in [(2,2),(3,2),(3,3)]:
        X=list(product(range(2),repeat=n))
        for enc in product(range(L),repeat=len(X)):
            cnt=[[ [0,0] for _ in range(n)] for _ in range(L)]
            for x,e in zip(X,enc):
                for i,v in enumerate(x):cnt[e][i][v]+=1
            errors=[F(sum(min(row[i]) for row in cnt),len(X)) for i in range(n)]
            eps=float(max(errors)); h=0 if eps==0 else -eps*log2(eps)-(1-eps)*log2(1-eps)
            assert log2(L)+1e-12>=n*(1-h);c+=1
    print(f'random-access entropy inequality: {c} small classical encoders (numerical entropy check only)')

if __name__=='__main__':
    check_resets();check_linear();check_rectangle();check_random_access()
