#!/usr/bin/env python3
"""Generate only untrusted data and composable kernel-computation theorems."""
import json,math,pathlib as P,sys
data=json.loads(P.Path(sys.argv[1]).read_text())
out=P.Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
header="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle.Graph\n"
def write(name, imports, body):
    (out/(name+".lean")).write_text("".join("import "+x+"\n" for x in imports)+header+body+"\nend Nightfall.Shuffle.Graph\n")
def pad(xs,default):
    d=(len(xs)-1).bit_length()
    return xs+[default]*((1<<d)-len(xs)),d
def lval(x): return "["+",".join(map(str,x))+"]"
def cval(x): return "("+",".join(map(str,x))+")"
def trie(xs,val):
    if all(x==xs[0] for x in xs):return ".leaf "+val(xs[0])
    h=len(xs)//2
    return ".fork ("+trie(xs[:h],val)+") ("+trie(xs[h:],val)+")"
def reftrie(xs):
    if len(xs)==1:return xs[0]
    h=len(xs)//2
    return ".fork ("+reftrie(xs[:h])+") ("+reftrie(xs[h:])+")"
def stats(rows):
    return (sum(r[0] for r in rows),sum(r[1] for r in rows),max((r[2] for r in rows),default=0))
def sval(a):return "⟨true,"+",".join(map(str,a))+"⟩"
def comb(a,b):return (a[0]+b[0],a[1]+b[1],max(a[2],b[2]))
def aggregate(parts,fun,prefix):
    """parts = [(name,start,length,stats)] sorted, no gaps."""
    lines=[];serial=0
    def rec(ps):
        nonlocal serial
        if len(ps)==1:return ps[0]
        j=len(ps)//2
        ln,s,a,u=rec(ps[:j]);rn,t,b,v=rec(ps[j:])
        assert s+a==t
        c=comb(u,v);serial+=1
        name=f"{prefix}Join{serial}"
        lines.append(f"theorem {name} : statsRange {fun} {a+b} {s} = {sval(c)} :=\n  stats_join (f:={fun}) (a:={a}) (b:={b}) (s:={s}) {ln} {rn}")
        return name,s,a+b,c
    p=rec(parts);return "\n".join(lines),p

# Matching tables: only factorial(2k-1) cut intervals, not all full windows.
body="def prev0 : Nat → Match := exactMatch 0\n"
for k in range(1,5):
    xs=data["cuts"][str(k)]
    assert len(xs)==math.factorial(2*k-1)
    xs,d=pad(xs,[0,2*k])
    body+=f"def cutTree{k} : Trie Cuts := {trie(xs,cval)}\n"
    body+=f"def table{k} : Nat → Cuts := checkedTable {k} {d} cutTree{k}\n"
    body+=f"def prev{k} : Nat → Match := matchFromCuts {k} table{k}\n"
    body+=f"def checkCut{k} : Nat → Stats := cutRow {2*k} prev{k-1} (trieGet cutTree{k} {d})\n"
write("GraphMatchData",["ShuffleGraphCounts"],body)
body="theorem prev0_eq : prev0=exactMatch 0 := rfl\n"
matchmods=[]
for k in range(1,5):
    V=math.factorial(2*k-1);parts=[]
    for s in range(0,V,64):
        length=min(64,V-s);name=f"matchCheck{k}_{s}"
        body+=f"theorem {name} : statsRange checkCut{k} {length} {s} = ⟨true,0,0,0⟩ := by decide +kernel\n"
        parts.append((name,s,length,(0,0,0)))
    joined,(name,s,len_,st)=aggregate(parts,f"checkCut{k}",f"Match{k}")
    body+=joined+"\n"
    d=(V-1).bit_length()
    body+=f"theorem table{k}_eq : table{k}=exactCuts {k} :=\n  cutTable_sound {k-1} {d} cutTree{k} prev{k-1} prev{k-1}_eq (congrArg Stats.ok {name})\n"
    body+=f"theorem prev{k}_eq : prev{k}=exactMatch {k} := by\n  unfold prev{k} exactMatch\n  rw [table{k}_eq]\n#print axioms prev{k}_eq\n"
    mod=f"GraphMatchProof{k}"
    write(mod,["GraphMatchData"] if k==1 else [f"GraphMatchProof{k-1}"],body)
    matchmods.append(mod);body=""
manifest={"match":matchmods,"graphs":{}}
for k in [4,5]:
    g=data["graphs"][str(k)];rows=g["rows"];polys=g["poly"];V=len(rows);L=13 if k==4 else 22
    assert V==math.factorial(2*k-1)
    assert stats(rows)==((2632,302,18) if k==4 else (132764,107480,34))
    xs,d=pad(polys,[1])
    chunk=min(1024,len(xs))
    # Each data module is compact, and only imports the certified generic core.
    chunks=[];dm=[]
    for a in range(0,len(xs),chunk*16):
        lines=[]
        for s in range(a,min(a+chunk*16,len(xs)),chunk):
            vals=xs[s:s+chunk]
            if all(x==vals[0] for x in vals):
                chunks.append(".leaf "+lval(vals[0]));continue
            name=f"polyChunk{k}_{s}"
            lines.append(f"def {name} : Trie (List Nat) := {trie(vals,lval)}")
            chunks.append(name)
        if lines:
            mod=f"GraphPolyData{k}_{a}";write(mod,["ShuffleGraphCounts"],"\n".join(lines));dm.append(mod)
    root=f"GraphRows{k}"
    body=f"def polyTree{k} : Trie (List Nat) := {reftrie(chunks)}\n"
    body+=f"def poly{k} : Nat → List Nat := trieGet polyTree{k} {d}\n"
    body+=f"def next{k} : Nat → List Nat := successors {k} prev{k-1}\n"
    body+=f"def row{k} : Nat → Stats := rowStats {V} {L} next{k} poly{k}\n"
    write(root,[f"GraphMatchProof{k-1}"]+dm,body)
    # 512 vertices per independently reusable object, 64 per reduction.
    groupcount=2 if k==4 else 24
    modlist=[];allparts=[]
    for a in range(0,V,512):
        stop=min(a+512,V);parts=[];body=""
        for s in range(a,stop,64):
            length=min(64,stop-s);st=stats(rows[s:s+length]);nm=f"rowProof{k}_{s}"
            body+=f"theorem {nm} : statsRange row{k} {length} {s} = {sval(st)} := by decide +kernel\n"
            parts.append((nm,s,length,st))
        joined,(nm,s,length,st)=aggregate(parts,f"row{k}",f"Row{k}_{a}_")
        body+=joined+"\n"
        name=f"rowsChecked{k}_{a}"
        body+=f"theorem {name} : statsRange row{k} {length} {s} = {sval(st)} := {nm}\n"
        mod=f"GraphProof{k}_{a}";write(mod,[root],body);modlist.append(mod)
        allparts.append((name,s,length,st))
    groupmods=[];groups=[];gparts=[]
    groupwidth=math.ceil(len(modlist)/groupcount)
    for i in range(0,len(modlist),groupwidth):
        group=modlist[i:i+groupwidth];parts=allparts[i:i+groupwidth]
        gi=len(groups)
        joined,(nm,s,length,st)=aggregate(parts,f"row{k}",f"Group{k}_{gi}_")
        name=f"groupChecked{k}_{gi}"
        body=joined+f"\ntheorem {name} : statsRange row{k} {length} {s} = {sval(st)} := {nm}\n"
        mod=f"GraphGroup{k}_{gi}"
        write(mod,group,body);groupmods.append(mod);groups.append({"id":gi,"mods":group,"terminal":mod})
        gparts.append((name,s,length,st))
    joined,(nm,s,length,st)=aggregate(gparts,f"row{k}",f"All{k}")
    E,W,D=st
    body=joined+f"\ntheorem graphStats{k} : statsRange row{k} {V} 0 = {sval(st)} := {nm}\n"
    body+=f"""theorem graph_counts_{k} :
    fac {2*k-1} = {V} ∧
    sumFrom (fun r => (successors {k} (exactMatch {k-1}) r).length) {V} 0 = {E} ∧
    sumFrom (walkCount (successors {k} (exactMatch {k-1})) {L}) {V} 0 = {W} ∧
    maxFrom (fun r => (poly{k} r).length-1) {V} 0 = {D} := by
  have h := certified_counts {V} {L} {E} {W} {D} next{k} poly{k} graphStats{k}
  have he : next{k}=successors {k} (exactMatch {k-1}) := by
    unfold next{k}
    rw [prev{k-1}_eq]
  rw [he] at h
  have hd := range_depth row{k} {V} 0
  rw [graphStats{k}] at hd
  exact ⟨by decide, h.1,h.2.1,hd.symm⟩
#print axioms graph_counts_{k}
"""
    terminal=f"GraphTerminal{k}";write(terminal,groupmods,body)
    manifest["graphs"][str(k)]={"data":dm+[root],"groups":groups,"terminal":terminal}
(out/"plan.json").write_text(json.dumps(manifest,indent=2))
print("generated",len(list(out.glob("*.lean"))),"Lean modules")
