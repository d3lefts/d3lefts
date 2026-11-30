#!/usr/bin/env python3
"""Untrusted DIMACS/LRAT search and proof-term source generator.
The Lean checker proves every used input clause and RUP step. No SAT result,
counts, or generator output is installed as an axiom.
"""
import argparse, itertools, json, pathlib, sys

def pairings(xs):
    if not xs:
        yield []
        return
    for j in range(1,len(xs)):
        for tail in pairings(xs[1:j]+xs[j+1:]):
            yield [(xs[0],xs[j])]+tail

def dims(k): return {2:6,3:12,4:26,5:44}[k]
def var(n,i,j): assert 0<=i<j<n; return i*n+j+1
def decode(n,z):
    i,j=divmod(abs(z)-1,n)
    assert 0<=i<j<n
    return i,j,z>0
def bstr(b): return 'true' if b else 'false'

def shuffle_meta(n,c,k):
    adj={}
    for z in c:
        i,j,_=decode(n,z)
        adj.setdefault(i,set()).add(j)
        adj.setdefault(j,set()).add(i)
    todo=set(adj); blocks=[]
    while todo:
        comp={min(todo)}; stack=list(comp)
        while stack:
            a=stack.pop()
            for b in adj[a]-comp:
                comp.add(b);stack.append(b)
        todo-=comp; blocks.append(sorted(comp))
    blocks.sort()
    t=len(blocks[0]); flat=[i for block in blocks for i in block]
    assert len(blocks)==k and all(len(b)==t for b in blocks)
    assert t>=2 and sorted(flat)==list(range(min(flat),min(flat)+k*t))
    assert len(c)==k*t*(t-1)//2
    return ['shuffle',min(flat),t,flat]

def generate(k,longpath,out):
    n=dims(k); clauses=[]; meta=[]
    def add(c,m): clauses.append(c);meta.append(m)
    for i,j,l in itertools.combinations(range(n),3):
        a,b,c=var(n,i,j),var(n,j,l),var(n,i,l)
        add([-a,-b,c],['tri',i,j,l,True])
        add([a,b,-c],['tri',i,j,l,False])
    for s in range(n-2*k+1):
        for pairs in pairings(list(range(s,s+2*k))):
            for sign in [-1,1]:
                c=[sign*var(n,i,j) for i,j in pairs]
                add(c,shuffle_meta(n,c,k))
    for line in (pathlib.Path(longpath).read_text().splitlines() if longpath else []):
        if not line.strip(): continue
        c=list(map(int,line.split()))
        assert c.pop()==0
        add(c,shuffle_meta(n,c,k))
    with open(out/'upper.cnf','w') as f:
        print('p cnf',n*n,len(clauses),file=f)
        for c in clauses: print(*c,0,file=f)
    (out/'input.json').write_text(json.dumps({'clauses':clauses,'meta':meta}))
    print(f'k={k} N={n} original clauses={len(clauses)}')

def reconstruct(k,out):
    n=dims(k); data=json.loads((out/'input.json').read_text())
    original={i+1:c for i,c in enumerate(data['clauses'])}
    adds={}; final=None
    with open(out/'upper.lrat') as f:
        for line in f:
            parts=line.split()
            if not parts or parts[0]=='c': continue
            if parts[1]=='d': continue
            row=list(map(int,parts)); cid=row[0]; split=row.index(0,1)
            c=row[1:split]; hints=row[split+1:]
            assert hints[-1]==0
            hints.pop()
            assert cid not in original and cid not in adds
            adds[cid]=(c,hints)
            if not c: final=cid
    assert final is not None,'no empty clause'
    needed=set(); stack=[final]
    while stack:
        i=stack.pop()
        if i in needed: continue
        needed.add(i)
        if i not in original:
            c,hs=adds[i]
            assert all(0<h<i for h in hs),'non-RUP inference in reachable trace'
            stack.extend(hs)
    order=sorted(needed)
    derived=sum(i in adds for i in order)
    print(f'trimmed original={len(order)-derived} derived={derived} total additions={len(adds)}')
    assert derived<=100000,'proof producer budget exceeded'
    def lit(z):
        i,j,b=decode(n,z); return f'⟨{i},{j},{bstr(b)}⟩'
    def ls(c): return '['+', '.join(map(lit,c))+']'
    def theorem(i):
        return f'theorem p_{i} (x : Word {n}) (hx : InjectiveWord x) (ha : ¬ ShuffleOfOrder {k} 2 x) : ClauseSat (wordVal x) c_{i} :=\n  '
    with open(out/'Upper.lean','w') as f:
        print('import ShufflePair\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\nnamespace Nightfall.Shuffle',file=f)
        for i in order:
            if i in original:
                c=original[i]; m=data['meta'][i-1]
                if m[0]=='tri':
                    _,a,b,l,d=m
                    print(f'def c_{i} : Clause := triangleClause {a} {b} {l} {bstr(d)}',file=f)
                    print(theorem(i)+f'triangle_clause_sound x ⟨{a},by decide⟩ ⟨{b},by decide⟩ ⟨{l},by decide⟩ {bstr(d)}',file=f)
                else:
                    _,s,t,ps=m
                    print(f'def c_{i} : Clause := {ls(c)}',file=f)
                    print(theorem(i)+f'pair_clause_sound hx ha c_{i} ⟨{s},{t},{ps}⟩ (by decide) (by decide +kernel)',file=f)
            else:
                c,hs=adds[i]; known=set(c); finished=False
                for h in hs:
                    hc=original[h] if h in original else adds[h][0]
                    residual=[z for z in hc if z not in known]
                    if not residual: finished=True; break
                    assert len(residual)==1,(i,h,residual)
                    known.add(-residual[0])
                assert finished,(i,'RUP failed')
                print(f'def c_{i} : Clause := {ls(c)}',file=f)
                hints='['+', '.join(f'c_{h}' for h in hs)+']'
                proof='⟨'+', '.join([f'p_{h} x hx ha' for h in hs]+['True.intro'])+'⟩'
                print(theorem(i)+f'rup_sound c_{i} {hints} {proof} (by decide +kernel)',file=f)
        print(f'theorem M{k}_upper : PairForces {k} {n} := by\n  intro x hx\n  classical\n  by_cases h : ShuffleOfOrder {k} 2 x\n  · exact h\n  · exact False.elim (empty_clause_false (p_{final} x hx h))\n#print axioms M{k}_upper\nend Nightfall.Shuffle',file=f)
    print('generated proof source bytes=',(out/'Upper.lean').stat().st_size)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['generate','reconstruct'])
    ap.add_argument('k',type=int,choices=[2,3,4,5])
    ap.add_argument('out',type=pathlib.Path)
    ap.add_argument('--long',type=pathlib.Path)
    a=ap.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    if a.mode=='generate': generate(a.k,a.long,a.out)
    else: reconstruct(a.k,a.out)
