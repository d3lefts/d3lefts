#!/usr/bin/env python3
"""Resume only unverified graph-count shards from the exact original workflow."""
import hashlib,json,os,pathlib as P,re,shutil,subprocess,sys,time,zipfile
ROOT=P.Path.cwd();k=int(sys.argv[1]);out=ROOT/"graph-recovery"
out.mkdir(exist_ok=True); archives=out/"archives";archives.mkdir(exist_ok=True)
obj=out/"objects";obj.mkdir(exist_ok=True);logs=out/"logs";logs.mkdir(exist_ok=True)
RUN=46378807831; SHA="f878ac65d076ee873ac416a873f3822132e4db7c"
base="/repos/d3lefts/d3lefts/actions/"
def api(s):
    flags=["--allow-escape-sequences"] if s.endswith("/logs") else []
    return subprocess.check_output(["gh","api",*flags,base+s])
def js(s):return json.loads(api(s))
def artifact(name):
    data=js(f"runs/{RUN}/artifacts?per_page=100")
    matches=[a for a in data["artifacts"] if a["name"]==name and not a["expired"]]
    assert len(matches)==1,(name,len(matches))
    a=matches[0]
    assert a["workflow_run"]["id"]==RUN and a["workflow_run"]["head_sha"]==SHA,a
    digest=a["digest"];assert re.fullmatch(r"sha256:[0-9a-f]{64}",digest)
    b=api(f"artifacts/{a['id']}/zip")
    assert hashlib.sha256(b).hexdigest()==digest[7:],name
    target=archives/name;target.mkdir(exist_ok=True);z=target/"archive.zip";z.write_bytes(b)
    with zipfile.ZipFile(z) as f:
        for entry in f.infolist():
            assert not P.PurePosixPath(entry.filename).is_absolute() and ".." not in P.PurePosixPath(entry.filename).parts
        f.extractall(target)
    (target/"metadata.json").write_text(json.dumps(a,indent=2))
    print("Recovered",name,a["id"],digest,flush=True)
    return target
def findfile(p,name):
    fs=list(p.rglob(name));assert len(fs)==1,(p,name,fs);return fs[0]
def jobmap():
    d=js(f"runs/{RUN}/jobs?per_page=100");return {j["name"]:j for j in d["jobs"]}
def waitjob(name):
    for _ in range(240):
        j=jobmap().get(name)
        if j and j["status"]=="completed":return j
        time.sleep(30)
    raise RuntimeError("timeout waiting for "+name)
prep=artifact("shuffle-graph-prep");src=findfile(prep,"plan.json").parent
data=artifact(f"shuffle-graph-data-{k}")
assert waitjob("prepare")["conclusion"]=="success"
assert waitjob("tables")["conclusion"]=="success"
assert waitjob(f"data ({k})")["conclusion"]=="success"
for f in data.rglob("*.olean"):shutil.copy2(f,obj/f.name)
plan=json.loads((src/"plan.json").read_text())["graphs"][str(k)]
lean=subprocess.check_output(["elan","which","lean"],text=True).strip()
env=dict(os.environ,LEAN_PATH=str(obj))
receipts=[]
def check(m):
    target=obj/(m+".olean");target.unlink(missing_ok=True)
    log=logs/(m+".log")
    for trial in range(2):
        with log.open("w") as f:
            r=subprocess.run([lean,"-o",str(target),m+".lean"],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=2700)
        s=log.read_text()
        if r.returncode==0 and not any(x in s for x in ["sorryAx","Lean.ofReduceBool","_native","error:"]):
            assert target.stat().st_size>0
            print("NEW:",m,flush=True)
            receipts.append({"module":m,"kind":"new","sha256":hashlib.sha256(target.read_bytes()).hexdigest()})
            return
        if "missing key: 'version'" not in s:break
    raise RuntimeError(m+"\n"+s[-5000:])
for g in plan["groups"]:
    i=g["id"];name=f"verify ({k}, {i})";j=waitjob(name)
    a=artifact(f"shuffle-graph-group-{k}-{i}")
    expected=g["mods"]+[g["terminal"]]
    if j["conclusion"]=="success":
        successful=set(expected)
    else:
        # Only an explicit post-success module marker authorizes reuse from a failed job.
        raw=api(f"jobs/{j['id']}/logs").decode("utf-8","replace")
        raw=re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]","",raw)
        (logs/f"original-{k}-{i}.log").write_text(raw)
        successful={m for m in expected if re.search(r"(?m)^[^\n]*\b"+re.escape(m)+r" checked\s*$",raw)}
    for m in expected:
        if m not in successful:continue
        f=findfile(a,m+".olean");log=findfile(a,m+".log");s=log.read_text()
        assert f.stat().st_size>0 and not any(x in s for x in ["sorryAx","Lean.ofReduceBool","_native","error:"]),(m,s[-1000:])
        shutil.copy2(f,obj/f.name)
        receipts.append({"module":m,"kind":"reused","job":j["id"],"sha256":hashlib.sha256(f.read_bytes()).hexdigest()})
    for m in expected:
        if m not in successful:check(m)
    print("Group",i,"complete; reused",len(successful),"of",len(expected),flush=True)
terminal=plan["terminal"]
check(terminal)
s=(logs/(terminal+".log")).read_text()
m=re.search(r"'Nightfall\.Shuffle\.Graph\.graph_counts_"+str(k)+r"' depends on axioms: \[([^\]]*)\]",s)
assert m and set(x.strip() for x in m.group(1).split(",") if x.strip())<={"propext","Classical.choice","Quot.sound"},s
print(s,flush=True)
(out/"receipt.json").write_text(json.dumps({"original_run":RUN,"original_sha":SHA,"k":k,"units":receipts},indent=2))
shutil.copy2(src/(terminal+".lean"),out/(terminal+".lean"))
