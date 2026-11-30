#!/usr/bin/env python3
"""Split the already generated N5 proof into dependency modules and kernel-check
them. This is untrusted orchestration: only Lean's imported checked declarations
and the terminal theorem establish the result. No SAT regeneration is needed.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import pathlib as P
import re
import subprocess
import time

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def split(src, dst, limit=220, size_limit=180000):
    text=src.read_text()
    starts=list(re.finditer(r"(?m)^def c_(\d+) : Clause :=",text))
    terminal=re.search(r"(?m)^theorem N[45]_bounded : BoundedForces [45] [34] [0-9]+ :=",text)
    assert terminal and starts and text.startswith("import ShuffleBounded\n")
    assert starts[-1].start()<terminal.start()
    tail=text[terminal.start():]
    assert re.search(r"#print axioms N[45]_bounded",tail)
    assert len(starts)>0
    dst.mkdir(parents=True,exist_ok=True)
    refs=re.compile(r"\b[cp]_(\d+)\b")
    owners={}
    blocks=[]
    current=[]
    current_size=0
    for i,m in enumerate(starts):
        stop=starts[i+1].start() if i+1<len(starts) else terminal.start()
        block=text[m.start():stop]
        cid=int(m.group(1))
        assert re.search(r"(?m)^theorem p_"+str(cid)+r"\b",block)
        assert cid not in owners and (not current or cid>current[-1][0])
        if current and (len(current)>=limit or current_size+len(block)>size_limit):
            blocks.append(current); current=[]; current_size=0
        current.append((cid,block))
        current_size+=len(block)
        owners[cid]=f"BoundedShard{len(blocks):04d}"
    if current: blocks.append(current)
    assert len(owners)==len(starts)
    plan={}
    header=("set_option maxRecDepth 100000\n"
            "set_option maxHeartbeats 0\n"
            "set_option linter.unusedVariables false\n"
            "namespace Nightfall.Shuffle\n")
    for j,group in enumerate(blocks):
        name=f"BoundedShard{j:04d}"
        body="".join(b for _,b in group)
        deps=sorted({owners[int(i)] for i in refs.findall(body)}-{name})
        assert all(d<name for d in deps),(name,deps)
        # Each original declaration is preserved verbatim; only imports and
        # namespace boundaries change.
        (dst/(name+".lean")).write_text(
            "import ShuffleBounded\n"+"".join(f"import {d}\n" for d in deps)
            +header+body+"end Nightfall.Shuffle\n")
        plan[name]={"deps":deps,"count":len(group)}
    deps=sorted({owners[int(i)] for i in refs.findall(tail)})
    (dst/"BoundedTerminal.lean").write_text(
        "import ShuffleBounded\n"+"".join(f"import {d}\n" for d in deps)
        +header+tail)
    plan["BoundedTerminal"]={"deps":deps,"count":1}
    (dst/"plan.json").write_text(json.dumps(plan,indent=2)+"\n")
    print(f"Recovered {len(starts)} clause/proof pairs; {len(blocks)} modules plus terminal",flush=True)

def build(src, obj, logs, workers, seconds):
    src=src.resolve();obj=obj.resolve();logs=logs.resolve()
    obj.mkdir(parents=True,exist_ok=True);logs.mkdir(parents=True,exist_ok=True)
    plan=json.loads((src/"plan.json").read_text())
    env=os.environ.copy()
    env["LEAN_PATH"]=str(obj)
    done=set();running={};remaining=set(plan)
    # A cache is keyed by the full artifact digest, dependency sources,
    # toolchain and this splitter. Additionally check the module and object bytes.
    def valid(name):
        manifest=obj/(name+".receipt.json")
        olean=obj/(name+".olean")
        if not manifest.is_file() or not olean.is_file(): return False
        try:
            m=json.loads(manifest.read_text())
            return (m["source"]==sha(src/(name+".lean"))
                    and m["object"]==sha(olean))
        except (OSError,ValueError,KeyError): return False

    def check(name):
        p=src/(name+".lean"); out=obj/(name+".olean")
        if valid(name) and name!="BoundedTerminal":
            return "reused"
        log=logs/(name+".log")
        stamp=obj/(name+".receipt.json")
        stamp.unlink(missing_ok=True)
        t=time.monotonic()
        with log.open("wb") as f:
            r=subprocess.run(["lean","-o",str(out),p.name],
                cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,
                timeout=seconds)
        s=log.read_text(errors="replace")
        if r.returncode or re.search(r"sorryAx|Lean\.ofReduceBool|_native|uses .sorry.",s):
            raise RuntimeError(f"{name} returned {r.returncode}:\n{s[-8000:]}")
        if name=="BoundedTerminal":
            line=next((l for l in s.splitlines() if re.search(r"'Nightfall.Shuffle.N[45]_bounded' depends on axioms:",l)),None)
            assert line is not None,s[-8000:]
            m=re.search(r"\[([^\]]*)\]",line)
            assert m and set(m.group(1).replace(" ","").split(","))<={"propext","Classical.choice","Quot.sound"},line
            print(line,flush=True)
        assert out.is_file(),name
        stamp.write_text(json.dumps({"source":sha(p),"object":sha(out)})+"\n")
        return f"checked ({time.monotonic()-t:.1f}s)"

    failure=None
    with cf.ThreadPoolExecutor(max_workers=workers) as ex:
        while remaining or running:
            ready=sorted(n for n in remaining if set(plan[n]["deps"])<=done)
            for n in ready[:max(0,workers-len(running))] if failure is None else []:
                remaining.remove(n)
                running[ex.submit(check,n)]=n
            if not running:
                if failure: break
                raise RuntimeError(f"blocked modules: {sorted(remaining)}")
            completed,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
            for fut in completed:
                n=running.pop(fut)
                try:
                    result=fut.result()
                    done.add(n)
                    print(f"{len(done)}/{len(plan)} {n}: {result}",flush=True)
                except Exception as e:
                    print(f"{n} FAILED: {e}",flush=True)
                    failure=e
            if failure and not running: break
    (logs/"completed.json").write_text(json.dumps(sorted(done))+"\n")
    if failure: raise failure
    assert "BoundedTerminal" in done
    print("Bounded-order terminal theorem checked; all dependency modules available.",flush=True)


def specialize(src,dst,k):
    import re
    cap={4:3,5:4}[k]; n={4:20,5:31}[k]
    s=src.read_text()
    assert s.startswith("import ShuffleBoolean\n")
    s=s.replace("import ShuffleBoolean\n","import ShuffleBounded\n",1)
    s=s.replace(f"¬ HasShuffle {k} x",f"¬ BoundedShuffle {k} {cap} x")
    s=s.replace(f"HasShuffle {k} x",f"BoundedShuffle {k} {cap} x")
    s=s.replace(f"N{k}_upper : Forces {k} {n}",f"N{k}_bounded : BoundedForces {k} {cap} {n}")
    s=s.replace(f"#print axioms N{k}_upper",f"#print axioms N{k}_bounded")
    s,count=re.subn(r"shuffle_clause_sound hx ha (c_\d+ ⟨[^\n]+?⟩) \(by decide \+kernel\)",r"bounded_clause_sound hx ha \1 (by decide) (by decide) (by decide +kernel)",s)
    assert count>0 and "shuffle_clause_sound" not in s and "HasShuffle" not in s
    dst.write_text(s)
    print(f"Strengthened {count} avoidance clauses to restricted-order semantics",flush=True)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("mode",choices=["split","build","specialize"])
    a.add_argument("source",type=P.Path)
    a.add_argument("modules",type=P.Path)
    a.add_argument("--k",type=int,choices=[4,5])
    a.add_argument("--objects",type=P.Path)
    a.add_argument("--logs",type=P.Path)
    a.add_argument("--workers",type=int,default=3)
    a.add_argument("--seconds",type=int,default=1800)
    x=a.parse_args()
    if x.mode=="specialize": specialize(x.source,x.modules,x.k)
    elif x.mode=="split": split(x.source,x.modules)
    else: build(x.modules,x.objects,x.logs,x.workers,x.seconds)
