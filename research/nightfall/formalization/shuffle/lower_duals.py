#!/usr/bin/env python3
"""Untrusted generator of integral duals and Lean witness instantiations.
Each generated inequality and label compression is checked by Lean. LP output
is not a premise. Only the already-certified ShuffleLower lemmas are used.
"""
import collections
import fractions
import math
import pathlib
import sys
import itertools
import numpy as np
from scipy.optimize import linprog

WORDS={
  2:[1,4,3,2,5],
  3:[1,11,9,4,5,6,7,8,3,2,10],
  4:[1,17,2,4,16,15,14,8,9,10,11,12,7,6,5,13,18,3,19],
  5:[1,26,2,25,24,10,11,12,13,23,22,16,15,14,9,17,18,19,20,21,8,7,6,5,27,28,29,4,30,3]
}
def cells(word):
    runs=[]
    for x in word:
        if runs and abs(x-runs[-1][-1])==1 and (len(runs[-1])==1 or x-runs[-1][-1]==runs[-1][-1]-runs[-1][-2]):
            runs[-1].append(x)
        else:
            runs.append([x])
    labels=[i for i,r in enumerate(runs) for _ in r]
    vals=[min(r) for r in runs]
    asc=[len(r)>1 and r[0]<r[-1] for r in runs]
    def cmp(a,b): return asc[a] if a==b else vals[a]<vals[b]
    assert all(cmp(labels[i],labels[j])==(word[i]<word[j]) for i in range(len(word)) for j in range(i+1,len(word)))
    return labels,vals,asc,cmp

def profiles(labels,start,stop,t):
    # labels identify contiguous runs; each multiplicity vector gives one profile.
    runs=[(x,len(list(g))) for x,g in itertools.groupby(labels[start:stop])]
    def go(i,left,seq):
        if not left:
            yield tuple(seq)
        elif i<len(runs):
            x,m=runs[i]
            for a in range(min(left,m)+1):
                yield from go(i+1,left-a,seq+[x]*a)
    return go(0,t,[])

def sig(cmp,p):
    return tuple(i<j and cmp(a,b) for i,a in enumerate(p) for j,b in enumerate(p))

def dual(cs,total):
    n=len(total)
    # If a cell never appears, a single positive coordinate suffices.
    for j in range(n):
        if total[j] and all(c[j]==0 for c in cs):
            return tuple(int(i==j) for i in range(n))
    A=np.array(cs,dtype=float)
    result=linprog(np.zeros(n),A_ub=np.vstack([A,-np.array(total)]),
          b_ub=np.r_[np.zeros(len(cs)),-1.],bounds=[(None,None)]*n,method="highs")
    assert result.success,result.message
    for cap in [64,1024,16384,1000000]:
        fr=[fractions.Fraction(float(x)).limit_denominator(cap) for x in result.x]
        den=math.lcm(*(x.denominator for x in fr))
        w=tuple(int(x*den) for x in fr)
        if sum(a*b for a,b in zip(total,w))>0 and all(sum(a*b for a,b in zip(c,w))<=0 for c in cs):
            g=math.gcd(*w)
            return tuple(x//g for x in w)
    raise RuntimeError("unable to rationalize dual")

def leanlist(a): return "["+", ".join(str(x) for x in a)+"]"
def tree(rows):
    if len(set(w for s,w in rows))==1:
        return ".leaf "+leanlist(rows[0][1])
    possible=[]
    for b in range(len(rows[0][0])):
        z=[r for r in rows if not r[0][b]]
        o=[r for r in rows if r[0][b]]
        if z and o: possible.append((max(len(z),len(o)),b,z,o))
    _,b,z,o=min(possible,key=lambda a:(a[0],a[1]))
    return f".node {b} ({tree(z)}) ({tree(o)})"

def disj(var,vals): return " ∨ ".join(f"{var} = {v}" for v in vals)
def cases(vals): return " | ".join(["rfl"]*len(vals))
def main(k,out):
    w=WORDS[k];n=len(w); labels,vals,asc,cmp=cells(w);m=len(vals)
    out.mkdir(parents=True,exist_ok=True)
    base=f"LowerData{k}"
    head="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle\n"
    with (out/(base+".lean")).open("w") as f:
        print("import ShuffleLower\n"+head,file=f)
        print(f"def value{k} (i : Nat) : Nat := ({leanlist(w)} : List Nat)[i]?.getD 0",file=f)
        print(f"def witness{k} : Word {n} := fun i => value{k} i.val",file=f)
        print(f"def labels{k} (i : Nat) : Nat := ({leanlist(labels)} : List Nat)[i]?.getD 0",file=f)
        print(f"def cmp{k} (a b : Nat) : Bool := if a = b then ([{', '.join(str(x).lower() for x in asc)}] : List Bool)[a]?.getD false else decide (({leanlist(vals)} : List Nat)[a]?.getD 0 < ({leanlist(vals)} : List Nat)[b]?.getD 0)",file=f)
        print(f"theorem injective{k} : InjectiveWord witness{k} := by\n  have h : allN {n} (fun i => allN {n} (fun j => decide (value{k} i = value{k} j → i = j))) = true := by decide +kernel\n  intro i j he\n  apply Fin.ext\n  exact (of_decide_eq_true (allN_at (allN_at h i.isLt) j.isLt) : value{k} i.val = value{k} j.val → i.val = j.val) he",file=f)
        print(f"theorem agree{k} : LabelsAgree witness{k} labels{k} cmp{k} := by\n  have h : allN {n} (fun i => allN {n} (fun j => decide (i < j → (cmp{k} (labels{k} i) (labels{k} j) = true ↔ value{k} i < value{k} j)))) = true := by decide +kernel\n  intro i j hij\n  exact (of_decide_eq_true (allN_at (allN_at h i.isLt) j.isLt) : i.val < j.val → (cmp{k} (labels{k} i.val) (labels{k} j.val) = true ↔ value{k} i.val < value{k} j.val)) hij",file=f)
        print("end Nightfall.Shuffle",file=f)
    names=[base]; ts=list(range(2,n//k+1))
    for t in ts:
        for s in range(n-k*t+1):
            c=collections.Counter(labels[s:s+k*t]);total=tuple(c[i] for i in range(m))
            groups=collections.defaultdict(set)
            count=0
            for p in profiles(labels,s,s+k*t,t):
                c=collections.Counter(p)
                groups[sig(cmp,p)].add(tuple(c[i] for i in range(m)));count+=1
            rows=[(p,dual(sorted(cs),total)) for p,cs in sorted(groups.items())]
            assert rows
            name=f"Lower{k}T{t}S{s}"
            names.append(name)
            with (out/(name+".lean")).open("w") as f:
                print(f"import {base}\n"+head,file=f)
                print(f"def dual{k}_{t}_{s} : DualTree := {tree(rows)}",file=f)
                print(f"theorem checked{k}_{t}_{s} : windowCheck {n} {k} {t} {s} labels{k} cmp{k} dual{k}_{t}_{s} = true := by\n  decide +kernel",file=f)
                print("end Nightfall.Shuffle",file=f)
            print(f"k={k} t={t} start={s} profiles={count} patterns={len(rows)}",flush=True)
    name=f"LowerTerminal{k}"
    with (out/(name+".lean")).open("w") as f:
        print("\n".join("import "+x for x in names)+"\n"+head,file=f)
        print(f"theorem avoidance{k} : ¬ HasShuffle {k} witness{k} := by\n  apply noShuffle_of_windows (by decide : 0 < {k}) labels{k} cmp{k} agree{k}\n  intro t s ht hs",file=f)
        if len(ts)>1:
            print(f"  have ht' : {disj('t',ts)} := by omega\n  rcases ht' with {cases(ts)}",file=f)
        else: print(f"  have he : t = {ts[0]} := by omega\n  subst t",file=f)
        for t in ts:
            ss=list(range(n-k*t+1))
            indent="    "
            print(f"  · have hs' : {disj('s',ss)} := by omega" if len(ts)>1 else f"  have hs' : {disj('s',ss)} := by omega",file=f)
            if len(ts)==1: indent="  "
            if len(ss)>1:
                print(f"{indent}rcases hs' with {cases(ss)}",file=f)
                for s in ss:print(f"{indent}· exact ⟨dual{k}_{t}_{s}, checked{k}_{t}_{s}⟩",file=f)
            else:
                print(f"{indent}subst s\n{indent}exact ⟨dual{k}_{t}_0, checked{k}_{t}_0⟩",file=f)
        print(f"theorem N{k}_lower : ¬ Forces {k} {n} := by\n  intro h\n  exact avoidance{k} (h witness{k} injective{k})\n#print axioms N{k}_lower\nend Nightfall.Shuffle",file=f)
    names.append(name)
    (out/"modules.txt").write_text("\n".join(names)+"\n")

if __name__=="__main__":
    main(int(sys.argv[1]),pathlib.Path(sys.argv[2]))
