from itertools import permutations, combinations
from collections import Counter
from multiprocessing import Pool
from functools import lru_cache
import time, json, os
from pysat.solvers import Solver

# Columns are m-bit masks modulo simultaneous complement, normalized to high bit 0.
# A whole-row negation is a common XOR translation. Choosing a column as origin
# normalizes one column to zero. Permuting rows acts on normalized masks.
@lru_cache(None)
def transforms(m):
    high=1<<(m-1); full=(1<<m)-1
    def norm(x):return x^full if x&high else x
    return [tuple(norm(sum(((x>>j)&1)<<k for k,j in enumerate(p))) for x in range(high)) for p in permutations(range(m))]

def orbit(m,c):
    for origin in set(c):
        a=tuple(x^origin for x in c)
        for t in transforms(m):
            yield tuple(sorted(t[x] for x in a))

def classify(m,n):
    reps=[(0,)]; inverse={(0,):(0,)}; counts=[1,1]
    for d in range(2,n+1):
        # Every extension has an origin 0 and an old prefix equivalent to a representative.
        todo={tuple(sorted(c+(x,))) for c in reps for x in range(1<<(m-1))}
        reps=[]; inverse={}
        while todo:
            c=min(todo); reps.append(c)
            for a in orbit(m,c):
                inverse[a]=c; todo.discard(a)
        counts.append(len(reps))
    return reps,inverse,counts

# all cube edges, with original masks. Variables S(h,y) say positive at reflected vertex.
# Zeros may be classed negative, a relaxation. Witness variable requires positive upper,
# nonpositive lower. Weight comparisons are a single orientation per pair per row.
def decide(args):
    c,m,n,k,excluded=args
    rows=[sum(((x>>h)&1)<<i for i,x in enumerate(c)) for h in range(m)]
    N=1<<n; full=N-1
    def S(h,y):return 1+h*N+y
    nxt=m*N+1; clauses=[]
    for h in range(m):
        for y in range(N):
            b=y.bit_count()
            if b<=n-k:clauses.append([-S(h,y)])
            if b>=k:clauses.append([S(h,y)])
            for i in range(n):
                if not y>>i&1:clauses.append([-S(h,y),S(h,y|1<<i)])
        if excluded is not None:
            for i,j in combinations(range(n),2):
                smaller=[]
                for p,x in enumerate(c):
                    if p in (i,j):continue
                    y=(x&((1<<h)-1))|((x>>(h+1))<<h)
                    if y>>4&1:y^=31
                    smaller.append(y)
                origin=smaller[0]; smaller=tuple(sorted(x^origin for x in smaller))
                if smaller in excluded:
                    mask=(1<<i)|(1<<j)
                    clauses.extend([[-S(h,mask)],[S(h,full^mask)]])
        for i,j in combinations(range(n),2):
            d=nxt;nxt+=1
            for y in range(N):
                if y&((1<<i)|(1<<j)):continue
                a,b=S(h,y|1<<i),S(h,y|1<<j)
                clauses.extend([[-d,-b,a],[d,-a,b]])
    for x in range(N):
        for i in range(n):
            if x>>i&1:continue
            w=[]
            for h,s in enumerate(rows):
                y=(x^s)&~(1<<i); a,b=S(h,y),S(h,y|1<<i)
                d=nxt;nxt+=1;w.append(d);clauses.extend([[-d,-a],[-d,b]])
            clauses.append(w)
    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        sat=solver.solve()
    return c,sat,len(clauses)

def check_upper(n):
    A=[[1,1,1,3,3,-4],[-2,-2,-2,3,3,-1],[3,3,3,1,1,-4],[-1,-1,-1,3,3,6],[3,3,3,1,1,8]]
    A=[v+[0]*(n-6) for v in A]+[[int(i==j) for i in range(n)] for j in range(6,n)]
    vals=[[sum(a*(1 if x>>i&1 else -1) for i,a in enumerate(v)) for x in range(1<<n)] for v in A]
    edges=[(x,x|1<<i) for x in range(1<<n) for i in range(n) if not x>>i&1]
    assert all(any(v[x]*v[y]<0 for v in vals) for x,y in edges)
    return len(edges)

def main():
    start=time.time(); out=[]
    with Pool(7) as pool:
        for n,m,k in [(2,1,1),(3,2,2),(4,3,3),(5,4,4),(7,5,5),(6,5,5),(8,6,7)]:
            reps,inv,counts=classify(m,n)
            print('orientation',n,m,counts,'time',round(time.time()-start,2),flush=True)
            if n==8: assert len(excluded)==sum(1 for c in inv6 if inv6[c] in unsat6)
            results=[]
            for j,r in enumerate(pool.imap_unordered(decide,((c,m,n,k,excluded if n==8 else None) for c in reps),chunksize=2),1):
                results.append(r)
                if j%500==0:print('progress',n,j,'sat',sum(x[1] for x in results),'elapsed',round(time.time()-start,2),flush=True)
            sats=[r[0] for r in results if r[1]]
            if n==6:
                unsat6={r[0] for r in results if not r[1]};inv6=inv;excluded={a for a,b in inv.items() if b in unsat6}
            else:assert not sats,(n,sats)
            d={'n':n,'m':m,'k':k,'orientation_counts':counts,'unsat':len(reps)-len(sats),'sat':sats,'clauses':sum(r[2] for r in results)};out.append(d)
            print(d,'seconds',round(time.time()-start,2),flush=True)
            with open('cube_result.json','w') as f:json.dump(out,f,indent=2)
    print('upper controls:',[(n,check_upper(n)) for n in [6,7,8]],flush=True)
if __name__=='__main__':main()
