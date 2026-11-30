#!/usr/bin/env python3
import concurrent.futures as C, json, os, pathlib as P, subprocess, sys
src=P.Path(sys.argv[1]).resolve(); obj=P.Path(sys.argv[2]).resolve(); logs=P.Path(sys.argv[3]).resolve(); group=int(sys.argv[4])
obj.mkdir(parents=True,exist_ok=True);logs.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(obj))
plan=json.loads((src/"split-plan.json").read_text())
def check(m):
    with (logs/(m+".log")).open("w") as f:
        p=subprocess.run(["lean","-o",str(obj/(m+".olean")),str(src/(m+".lean"))],env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1800)
    if p.returncode: raise RuntimeError(m+"\n"+(logs/(m+".log")).read_text()[-5000:])
    print(m+" checked",flush=True)
for w in plan["groups"][group]:
    p=plan["windows"][w]
    check(p["data"])
    with C.ThreadPoolExecutor(max_workers=2) as ex:
        list(ex.map(check,p["branches"]))
    check(w)
