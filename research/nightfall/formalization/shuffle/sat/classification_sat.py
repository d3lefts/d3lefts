#!/usr/bin/env python3
"""Untrusted proof search. Only the generated Lean terms certify exhaustion."""
import argparse, itertools, json, math, pathlib, sys
import upper_sat as u

def decode_rank(w,r):
    pool=list(range(1,w+1)); out=[]
    for i in range(w-1,-1,-1):
        q,r=divmod(r,math.factorial(i)); out.append(pool.pop(q))
    assert r==0
    return out

def records(k):
    if k==4: return []
    rows=[]
    for line in pathlib.Path(__file__).parent.parent.joinpath("exception_records.txt").read_text().splitlines():
        idx,s,p,rs,ps=line.split()
        rows.append((int(idx),[decode_rank(10,int(r)) for r in rs.split(",")]))
    assert len(rows)==8 and len({str(w) for _,w in rows})==8
    return sorted(rows)

def blockers(k):
    n=u.dims(k); w=2*k
    result=[]
    for idx,ws in records(k):
        assert len(ws)==n-w+1
        for p in ws: assert sorted(p)==list(range(1,w+1))
        rel={}
        for s,p in enumerate(ws):
            for i,j in itertools.combinations(range(w),2):
                pair=(s+i,s+j); val=p[i]<p[j]
                assert pair not in rel or rel[pair]==val
                rel[pair]=val
        assert set(rel)=={(i,j) for i in range(n) for j in range(i+1,min(n,i+w))}
        result.append((idx,ws,[-u.var(n,i,j) if val else u.var(n,i,j) for (i,j),val in sorted(rel.items())]))
    return result

def leanlist(x):
    return '['+', '.join(leanlist(a) if isinstance(a,list) else str(a) for a in x)+']'

def generate(k,longpath,out):
    # Preserve only direct triple clauses. Quadruple clauses depend on
    # transitive closure and cannot certify a direct-triple classification.
    n=u.dims(k); w=2*k
    direct=[]
    for line in longpath.read_text().splitlines():
        z=list(map(int,line.split()))
        if not z: continue
        assert z.pop()==0
        m=u.shuffle_meta(n,z,k)
        if m[2]==3:
            assert all(j-i<w for i,j,_ in [u.decode(n,v) for v in z])
            direct.append(z)
        else: assert m[2]==4
    triplefile=out/'direct.txt'
    triplefile.write_text(''.join(' '.join(map(str,c))+' 0\n' for c in direct))
    u.generate(k,triplefile,out)
    data=json.loads((out/'input.json').read_text())
    bl=blockers(k)
    for idx,ws,c in bl:
        data['clauses'].append(c);data['meta'].append(['exception',idx])
    (out/'input.json').write_text(json.dumps(data))
    with (out/'upper.cnf').open('w') as f:
        print('p cnf',n*n,len(data['clauses']),file=f)
        for c in data['clauses']: print(*c,0,file=f)
    with (out/'ExceptionClauses.lean').open('w') as f:
        print('import ShuffleGlobalExceptions\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle',file=f)
        print('def exceptionWindows : List (List (List Nat)) := '+leanlist([ws for _,ws,_ in bl]),file=f)
        print(f'def exceptionClauses : List Clause := exceptionWindows.map (rootBlocker {n} {w})',file=f)
        print(f'theorem exceptionWindows_count : exceptionWindows.length = {len(bl)} := by decide +kernel',file=f)
        print(f'theorem exceptionWindows_distinct : exceptionWindows.eraseDups.length = {len(bl)} := by decide +kernel',file=f)
        print('end Nightfall.Shuffle',file=f)
    print(f'new classification instance: k={k} direct clauses={len(direct)} exception blockers={len(bl)}',flush=True)

def reconstruct(k,out):
    n=u.dims(k); w=2*k
    data=json.loads((out/'input.json').read_text())
    original={i+1:c for i,c in enumerate(data['clauses'])}
    adds={}; final=None
    with (out/'upper.lrat').open() as f:
        for line in f:
            parts=line.split()
            if not parts or parts[0]=='c' or parts[1]=='d': continue
            row=list(map(int,parts)); cid=row[0]; split=row.index(0,1)
            c=row[1:split]; hints=row[split+1:]
            assert hints[-1]==0;hints.pop()
            assert cid not in original and cid not in adds
            adds[cid]=(c,hints)
            if not c: final=cid
    assert final is not None
    needed=set(); stack=[final]
    while stack:
        i=stack.pop()
        if i in needed:continue
        needed.add(i)
        if i not in original:
            c,hs=adds[i];assert all(0<h<i for h in hs)
            stack.extend(hs)
    order=sorted(needed)
    assert len(order)<=140000
    def lit(z):
        i,j,b=u.decode(n,z);return f'⟨{i},{j},{u.bstr(b)}⟩'
    def ls(c):return '['+', '.join(map(lit,c))+']'
    def theorem(i):
        return f'theorem p_{i} (x : Word {n}) (hx : InjectiveWord x) (hp : ¬ ShuffleOfOrder {k} 2 x) (ht : ¬ DirectTriple {k} {w} x) (he : ∀ c ∈ exceptionClauses, ClauseSat (wordVal x) c) : ClauseSat (wordVal x) c_{i} :=\n  '
    with (out/'Upper.lean').open('w') as f:
        print('import ExceptionClauses\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle',file=f)
        for i in order:
            if i in original:
                c=original[i]; m=data['meta'][i-1]
                if m[0]=='tri':
                    _,a,b,l,d=m
                    print(f'def c_{i} : Clause := triangleClause {a} {b} {l} {u.bstr(d)}',file=f)
                    print(theorem(i)+f'triangle_clause_sound x ⟨{a},by decide⟩ ⟨{b},by decide⟩ ⟨{l},by decide⟩ {u.bstr(d)}',file=f)
                elif m[0]=='exception':
                    print(f'def c_{i} : Clause := {ls(c)}',file=f)
                    print(theorem(i)+f'he c_{i} (by decide +kernel)',file=f)
                else:
                    _,s,t,ps=m
                    print(f'def c_{i} : Clause := {ls(c)}',file=f)
                    if t==2:
                        print(theorem(i)+f'pair_clause_sound hx hp c_{i} ⟨{s},{t},{ps}⟩ (by decide) (by decide +kernel)',file=f)
                    else:
                        assert t==3
                        print(theorem(i)+f'directTriple_clause_sound hx ht c_{i} ⟨{s},{t},{ps}⟩ (by decide) (by decide +kernel) (by decide +kernel)',file=f)
            else:
                c,hs=adds[i];known=set(c);finished=False
                for h in hs:
                    hc=original[h] if h in original else adds[h][0]
                    residual=[z for z in hc if z not in known]
                    if not residual:finished=True;break
                    assert len(residual)==1,(i,h,residual)
                    known.add(-residual[0])
                assert finished
                print(f'def c_{i} : Clause := {ls(c)}',file=f)
                hints='['+', '.join(f'c_{h}' for h in hs)+']'
                proof='⟨'+', '.join([f'p_{h} x hx hp ht he' for h in hs]+['True.intro'])+'⟩'
                print(theorem(i)+f'rup_sound c_{i} {hints} {proof} (by decide +kernel)',file=f)
        print(f'''theorem global_classification_{k} (x : Word {n}) (hx : InjectiveWord x) :
    ShuffleOfOrder {k} 2 x ∨ DirectTriple {k} {w} x ∨
      ∃ ws ∈ exceptionWindows, ∀ i j : Nat, i<j → j<{n} → j<i+{w} →
        wordVal x i j = directWindows {w} ws i j := by
  classical
  by_cases hp : ShuffleOfOrder {k} 2 x
  · exact Or.inl hp
  by_cases ht : DirectTriple {k} {w} x
  · exact Or.inr (Or.inl ht)
  by_cases he : ∃ c ∈ exceptionClauses, ¬ ClauseSat (wordVal x) c
  · obtain ⟨c,hc,hn⟩ := he
    obtain ⟨ws,hm,heq⟩ := List.mem_map.mp hc
    subst c
    exact Or.inr (Or.inr ⟨ws,hm,rootBlocker_matches (not_sat_allFalse hn)⟩)
  · have hs : ∀ c ∈ exceptionClauses, ClauseSat (wordVal x) c := by
      intro c hc
      by_contra hn
      exact he ⟨c,hc,hn⟩
    exact False.elim (empty_clause_false (p_{final} x hx hp ht hs))
#print axioms global_classification_{k}
end Nightfall.Shuffle''',file=f)
    print(f'classification proof: {len(order)} RUP and input clauses, {(out/"Upper.lean").stat().st_size} bytes',flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['generate','reconstruct'])
    ap.add_argument('k',type=int,choices=[4,5])
    ap.add_argument('out',type=pathlib.Path)
    ap.add_argument('--long',type=pathlib.Path)
    a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    if a.mode=='generate':generate(a.k,a.long,a.out)
    else:reconstruct(a.k,a.out)
