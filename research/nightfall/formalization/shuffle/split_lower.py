#!/usr/bin/env python3
"""Subdivide the already proved profile checker. No external computation trusted."""
import pathlib as P, sys, re, json
from lower_duals import WORDS, cells, main as original

out=P.Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
original(5,out)
labels=cells(WORDS[5])[0]
header="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Nightfall.Shuffle\n"
modules=(out/"modules.txt").read_text().splitlines()
plan={}
def write(name,imports,body):
    (out/(name+".lean")).write_text("".join("import "+m+"\n" for m in imports)+header+body+"\nend Nightfall.Shuffle\n")
def lst(xs): return "["+",".join(map(str,xs))+"]"
for name in modules[1:-1]:
    m=re.fullmatch(r"Lower5T(\d+)S(\d+)",name);assert m
    t,s=map(int,m.groups());stop=s+5*t
    source=(out/(name+".lean")).read_text()
    data=source.split("theorem checked5_",1)[0].rstrip()+"\nend Nightfall.Shuffle\n"
    data_name=name+"Data"
    (out/(data_name+".lean")).write_text(data)
    tree=f"dual5_{t}_{s}"
    test=f"(profileTest 5 {t} cmp5 {tree})"
    def prop(rem,start,rev):
        return f"checkProfiles labels5 {stop} {test} {rem} {start} {lst(rev)} = true"
    def choices(start):
        return [i for i in range(start,stop) if i==start or labels[i-1]!=labels[i]]
    def parent(prefix,rem,start,rev,child):
        body=f"theorem {prefix} : {prop(rem,start,rev)} := by\n"
        if start==stop:
            return body+"  decide +kernel\n"
        body+=f"  apply lower_profile_step\n  intro d hd hf\n"
        body+="  have h : "+" ∨ ".join(f"d={i-start}" for i in range(start,stop))+" := by omega\n"
        if stop-start>1:body+="  rcases h with "+" | ".join("rfl" for _ in range(start,stop))+"\n"
        else:body+="  subst d\n"
        for i in range(start,stop):
            indent="  · " if stop-start>1 else "  "
            if i in child:
                body+=indent+"exact "+child[i]+"\n"
            else:
                body+=indent+f"have hfalse : firstInRun labels5 {start} ({start}+{i-start}) = false := by decide +kernel\n"
                body+="    rw [hfalse] at hf\n" if stop-start>1 else "  rw [hfalse] at hf\n"
                body+="    contradiction\n" if stop-start>1 else "  contradiction\n"
        return body
    # Each first-choice subtree is independently compiled. Large windows
    # split a second level, so the kernel never normalizes an entire tree
    # of profiles in one reduction.
    branches=[]; child={}
    depth2=(t>=4)
    for i in choices(s):
        bname=f"{name}B{i}"
        child[i]=f"check_{bname}"
        rem=t-1;start=i+1;rev=[labels[i]]
        if depth2 and rem>0 and start<stop:
            body=""; grand={}
            for j in choices(start):
                leaf=f"check_{bname}_{j}"
                grand[j]=leaf
                body+=f"theorem {leaf} : {prop(rem-1,j+1,[labels[j]]+rev)} := by decide +kernel\n"
            body+=parent(child[i],rem,start,rev,grand)
        else:
            body=f"theorem {child[i]} : {prop(rem,start,rev)} := by decide +kernel\n"
        write(bname,[data_name,"ShuffleLowerSplit"],body)
        branches.append(bname)
    body=parent(f"profiles_{name}",t,s,[],child)
    body+=f"theorem positive_{name} : allDual (fun w => decide (0 < windowTotal 30 5 {t} {s} labels5 w)) {tree}=true := by decide +kernel\n"
    body+=f"theorem checked5_{t}_{s} : windowCheck 30 5 {t} {s} labels5 cmp5 {tree}=true := lower_window_assemble positive_{name} profiles_{name}\n"
    body+=f"#print axioms checked5_{t}_{s}\n"
    write(name,[data_name,"ShuffleLowerSplit"]+branches,body)
    plan[name]={"data":data_name,"branches":branches}
# Balance across distinct windows, expensive t=6 gets its own job.
groups=[[],[],[],[],[],[],[],[],[]]
for name in plan:
    t,s=map(int,re.fullmatch(r"Lower5T(\d+)S(\d+)",name).groups())
    if t==6:g=8
    elif t==5:g=6+s%2
    elif t==4:g=4+s%2
    elif t==3:g=2+s%2
    else:g=s%2
    groups[g].append(name)
(out/"split-plan.json").write_text(json.dumps({"windows":plan,"groups":groups},indent=2))
