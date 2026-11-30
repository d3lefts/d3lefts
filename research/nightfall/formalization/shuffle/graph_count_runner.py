#!/usr/bin/env python3
import json, pathlib as P, subprocess, sys, os, concurrent.futures as C
src=P.Path(sys.argv[1]).resolve();obj=P.Path(sys.argv[2]).resolve();logs=P.Path(sys.argv[3]).resolve()
mode=sys.argv[4];k=int(sys.argv[5]) if len(sys.argv)>5 else 0
obj.mkdir(parents=True,exist_ok=True);logs.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(obj));plan=json.loads((src/"plan.json").read_text())
def check(m):
    log=logs/(m+".log")
    with log.open("w") as f:
        r=subprocess.run(["lean","-o",str(obj/(m+".olean")),m+".lean"],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=2700)
    s=log.read_text()
    if r.returncode or any(t in s for t in ["sorryAx","Lean.ofReduceBool","_native","error:"]):
        raise RuntimeError(m+"\n"+s[-5000:])
    print(m+" checked",flush=True)
def par(ms):
    with C.ThreadPoolExecutor(max_workers=2) as e:list(e.map(check,ms))
if mode=="tables":
    check("GraphMatchData")
    for m in plan["match"]:check(m)
elif mode=="data":
    ms=plan["graphs"][str(k)]["data"];par(ms[:-1]);check(ms[-1])
elif mode=="group":
    gs=plan["graphs"][str(k)]["groups"];i=int(sys.argv[6])
    if i<len(gs):
        g=gs[i];par(g["mods"]);check(g["terminal"])
    else:print("no group",i,flush=True)
elif mode=="terminal":
    check(plan["graphs"][str(k)]["terminal"])
else:raise ValueError(mode)
