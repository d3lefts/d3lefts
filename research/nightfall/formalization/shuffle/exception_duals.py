#!/usr/bin/env python3
"""Untrusted exceptional-record certificate producer; Lean verifies all claims."""
import sys, pathlib, itertools, collections, math
from lower_duals import dual, tree, leanlist

def decode(n,r):
    pool=list(range(1,n+1));out=[]
    for i in range(n-1,-1,-1):
        q,r=divmod(r,math.factorial(i));out.append(pool.pop(q))
    assert r==0
    return out

def read_records():
    out={}
    for line in pathlib.Path(__file__).with_name("exception_records.txt").read_text().splitlines():
        idx,s,p,rs,ps=line.split()
        out[int(idx)]=(int(s)-1,int(p),[decode(10,int(r)) for r in rs.split(",")],[int(q)-1 for q in ps.split(",")])
    return out

def main(idx,out):
    out.mkdir(parents=True,exist_ok=True)
    start,rank,ws,positions=read_records()[idx]
    direct=[set() for _ in range(31)]
    for s,p in enumerate(ws):
        for i,j in itertools.combinations(range(10),2):
            a,b=s+i,s+j
            if p[i]<p[j]:direct[a].add(b)
            else:direct[b].add(a)
    reach=[s.copy() for s in direct]
    for m in range(31):
        for i in range(31):
            if m in reach[i]:reach[i]|=reach[m]
    assert all(i not in reach[i] for i in range(31))
    def path(a,b):
        q=collections.deque([(a,[])]);seen={a}
        while q:
            i,p=q.popleft()
            if i==b:return p
            for j in sorted(direct[i]-seen):
                seen.add(j);q.append((j,p+[j]))
        raise ValueError((a,b))
    p=decode(4,rank);paths=[]
    for j in range(5):
        xs=positions[4*j:4*j+4]
        for a,b in itertools.combinations(range(4),2):
            u,v=(xs[a],xs[b]) if p[a]<p[b] else (xs[b],xs[a])
            paths.append(f"⟨{u},{v},{leanlist(path(u,v))}⟩")
    header="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle\n"
    base=f"ExData{idx}";names=[base]
    with (out/(base+".lean")).open("w") as f:
        print("import ShuffleExceptions\n"+header,file=f)
        print(f"def labels{idx} : List (List Nat) := ["+",".join(leanlist(x) for x in ws)+"]",file=f)
        print(f"def direct{idx} := directWindows 10 labels{idx}",file=f)
        print(f"def reach{idx} := RelTable {leanlist([sum(1<<j for j in s) for s in reach])}",file=f)
        print(f"theorem encloses{idx} : enclosesCheck 31 direct{idx} reach{idx}=true := by decide +kernel",file=f)
        print(f"def paths{idx} : List PathRecord := ["+",".join(paths)+"]",file=f)
        print(f"def cert{idx} : RawCertificate := ⟨{start},4,{leanlist(positions)}⟩",file=f)
        print(f"theorem quad{idx} (x : Word 31) (hx : Realizes (BComparison 31 direct{idx}) x) : ShuffleOfOrder 5 4 x :=\n  quadruple_from_paths paths{idx} cert{idx} (by decide) (by decide +kernel) (by decide +kernel) x hx\n#print axioms quad{idx}\nend Nightfall.Shuffle",file=f)
    for s in range(17):
        groups=collections.defaultdict(list);total=tuple(int(s<=i<s+15) for i in range(31))
        for xs in itertools.combinations(range(s,s+15),3):
            if not all(b in reach[a] or a in reach[b] for a,b in itertools.combinations(xs,2)):continue
            signature=tuple(i<j and b in reach[a] for i,a in enumerate(xs) for j,b in enumerate(xs))
            groups[signature].append(tuple(int(i in xs) for i in range(31)))
        rows=[(p,dual(cs,total)) for p,cs in sorted(groups.items())]
        if not rows: rows=[((False,)*9,tuple(int(i==s) for i in range(31)))]
        name=f"Ex{idx}S{s}";names.append(name)
        with (out/(name+".lean")).open("w") as f:
            print(f"import {base}\n"+header,file=f)
            print(f"def exDual{idx}_{s} : DualTree := {tree(rows)}",file=f)
            print(f"theorem exCheck{idx}_{s} : relWindowCheck 31 5 3 {s} reach{idx} exDual{idx}_{s}=true := by decide +kernel",file=f)
            print("end Nightfall.Shuffle",file=f)
        print(f"record={idx} start={s} classes={len(rows)}",flush=True)
    term=f"ExTerminal{idx}"
    with (out/(term+".lean")).open("w") as f:
        print("\n".join("import "+n for n in names)+"\n"+header,file=f)
        print(f"theorem noTriple{idx} : ¬ ∃ p : Partition 31 5 3, ∃ pat : Fin 3 → Nat,\n  (∀ i j, pat i=pat j → i=j) ∧ ForcedPattern (Closure (BComparison 31 direct{idx})) p pat := by\n  apply noForcedTriple encloses{idx}\n  intro s hs\n  have h : "+" ∨ ".join(f"s = {i}" for i in range(17))+" := by omega\n  rcases h with "+" | ".join(["rfl"]*17),file=f)
        for s in range(17): print(f"  · exact ⟨exDual{idx}_{s},exCheck{idx}_{s}⟩",file=f)
        print(f"#print axioms noTriple{idx}\nend Nightfall.Shuffle",file=f)
    names.append(term)
    (out/"modules.txt").write_text("\n".join(names)+"\n")

def orbit(out):
    records=read_records()
    ids=sorted(records)
    ws=[records[i][2] for i in ids]
    def rev(w):return [p[::-1] for p in w[::-1]]
    def comp(w):return [[11-x for x in p] for p in w]
    a=ws[0];b=ws[1]
    orbit1=[a,rev(a),comp(a),rev(comp(a))]
    orbit2=[b,rev(b),comp(b),rev(comp(b))]
    assert len(set(str(w) for w in orbit1+orbit2))==8
    assert set(map(str,ws))==set(map(str,orbit1+orbit2))
    with out.open("w") as f:
        print("import ShuffleExceptions\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle",file=f)
        print("def exceptionalWalks : List (List (List Nat)) := ["+",".join("["+",".join(leanlist(p) for p in w)+"]" for w in ws)+"]",file=f)
        print("def reverseWalk (w : List (List Nat)) := w.reverse.map List.reverse\ndef complementWalk (w : List (List Nat)) := w.map (List.map (fun v => 11-v))",file=f)
        print("def orbitWalk (w : List (List Nat)) := [w,reverseWalk w,complementWalk w,reverseWalk (complementWalk w)]",file=f)
        print("def orbitUnion := orbitWalk (exceptionalWalks[0]?.getD []) ++ orbitWalk (exceptionalWalks[1]?.getD [])",file=f)
        print("theorem exceptional_two_orbits : (orbitUnion.all (fun w => decide (w ∈ exceptionalWalks)) && exceptionalWalks.all (fun w => decide (w ∈ orbitUnion))) = true ∧ orbitUnion.eraseDups.length=8 := by constructor <;> decide +kernel\n#print axioms exceptional_two_orbits\nend Nightfall.Shuffle",file=f)
if __name__=="__main__":
    if sys.argv[1]=="orbits":orbit(pathlib.Path(sys.argv[2]))
    else:main(int(sys.argv[1]),pathlib.Path(sys.argv[2]))
