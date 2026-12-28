from replay_cube import *
from pysat.card import CardEnc, EncType

def formula(c,n,miss):
    m=5; N=1<<n;full=N-1
    rows=[sum(((x>>h)&1)<<i for i,x in enumerate(c)) for h in range(m)]
    edges=[(x,i) for x in range(N) for i in range(n) if not x>>i&1]
    def S(h,y):return 1+h*N+y
    nxt=m*N+1;clauses=[]
    E={e:nxt+j for j,e in enumerate(edges)};nxt+=len(E)
    card=CardEnc.atmost(list(E.values()),bound=miss,top_id=nxt-1,encoding=EncType.seqcounter);clauses.extend(card.clauses);nxt=card.nv+1
    # Emamy-Khansary–Ziegler (2001): S(5,4)=78 and S(6,4)<=187.
    # If row h slices no edge in a face F, at least deficit(F) edges of F
    # are exceptions. Exemption bit B(F) may be true only in this case.
    faces=[]
    for fixedsize,deficit in [(2,2),(1,5)]:
        for coords in combinations(range(n),fixedsize):
            fixed=sum(1<<i for i in coords)
            for sel in range(1<<fixedsize):
                q=sum((1<<i) for j,i in enumerate(coords) if sel>>j&1)
                lost=[E[x,d] for x,d in edges if (x&fixed)==q and not fixed>>d&1]
                bad=None
                if miss>=deficit:
                    bad=nxt;nxt+=1
                    cap=CardEnc.atleast(lost,bound=deficit,top_id=nxt-1,encoding=EncType.seqcounter)
                    nxt=cap.nv+1
                    clauses.extend([[-bad]+z for z in cap.clauses])
                faces.append((fixed,q,bad))
    for h,s in enumerate(rows):
        for fixed,q,bad in faces:
            y=(q^s)&fixed;ex=[] if bad is None else [bad]
            clauses.extend([[-S(h,y)]+ex,[S(h,y|(full^fixed))]+ex])
        for y in range(N):
            for i in range(n):
                if not y>>i&1:clauses.append([-S(h,y),S(h,y|1<<i)])
        comp={}
        for i,j in combinations(range(n),2):
            d=nxt;nxt+=1;comp[i,j]=d
            for y in range(N):
                if y&((1<<i)|(1<<j)):continue
                a,b=S(h,y|1<<i),S(h,y|1<<j)
                clauses.extend([[-d,-b,a],[d,-a,b]])
        # Choose a strict total ordering of coefficient magnitudes, resolving ties
        # arbitrarily. For each ascending triple exclude the two directed cycles.
        for i,j,k in combinations(range(n),3):
            a,b,d=comp[i,j],comp[j,k],comp[i,k]
            clauses.extend([[-a,-b,d],[a,b,-d]])
    for x,i in edges:
        w=[E[x,i]]
        for h,s in enumerate(rows):
            y=(x^s)&~(1<<i);a,b=S(h,y),S(h,y|1<<i)
            d=nxt;nxt+=1;w.append(d);clauses.extend([[-d,-a],[-d,b],[d,a,-b],[-E[x,i],-d]])
        clauses.append(w)
    return clauses,nxt-1,E,rows

def test(args):
    c,n,miss=args;clauses,nvars,E,rows=formula(c,n,miss)
    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        sat=solver.solve(); model=solver.get_model() if sat else []
    marked=[e for e,d in E.items() if sat and model[d-1]>0]
    return c,sat,marked,len(clauses)

if __name__=='__main__':
    import sys
    miss=int(sys.argv[1]);reps,_,_=classify(5,7);t=time.time();results=[]
    with open('robust_exact_'+str(miss)+'.jsonl','w') as out, Pool(3) as p:
        for k,r in enumerate(p.imap_unordered(test,((c,7,miss) for c in reps),chunksize=1),1):
            results.append(r);out.write(json.dumps(r)+'\n');out.flush()
            if r[1]:print('SAT relaxation',r,flush=True)
            if k%20==0:print('progress',k,'sat',sum(x[1] for x in results),'elapsed',time.time()-t,flush=True)
    print('final',len(results),'sat',sum(x[1] for x in results),'clauses',sum(x[3] for x in results),'seconds',time.time()-t,flush=True)
    with open('robust_exact_'+str(miss)+'.json','w') as f:json.dump(results,f)
