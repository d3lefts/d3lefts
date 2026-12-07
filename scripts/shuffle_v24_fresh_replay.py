#!/usr/bin/env python3
"""Fresh source replay of each historical Shuffle endpoint, bound to v2.4.
Archive ZIPs supply source bytes only. Never import archived .olean or receipts.
"""
import hashlib, io, json, os, pathlib as P, re, shutil, subprocess as S, sys, tarfile, zipfile
from collections import defaultdict

root=P.Path.cwd()
inventory=json.loads((root/".nightfall/coverage/shuffle-v2-4.json").read_text())
assert inventory["coverage_id"]=="shuffle-v2-4"
assert inventory["manuscript_sha256"]=="23022990ce672adb7561c1b4870dd95c9547264824f14aed6ba778bffb0199e8"
rows=inventory["archived_receipts"]
expected={d for ob in inventory["obligations"] for d in ob["declarations"]}
assert len(expected)==104 and len(inventory["obligations"])==29 and len(rows)==29
assert expected=={d for row in rows for d in row["declarations"]}
i=int(sys.argv[1]); row=rows[i]
out=root/"shuffle-v24-evidence";out.mkdir()
work=root/"shuffle-v24-source";work.mkdir()
project=root/"research/nightfall/shuffle-v24-fresh/project";project.mkdir(parents=True)
provenance={}
def command(*cmd, **kw):
    print("+",*cmd,flush=True);return S.check_output(cmd,**kw)
def run(*cmd, **kw):
    print("+",*cmd,flush=True);S.run(cmd,check=True,**kw)
def sha(data):return hashlib.sha256(data).hexdigest()
def api(path):return command("gh","api",path)
def save():
    (out/"source-provenance.json").write_text(json.dumps(provenance,indent=2,sort_keys=True))
    (out/"scope.json").write_text(json.dumps({"coverage_id":inventory["coverage_id"],"manuscript_sha256":inventory["manuscript_sha256"],"index":i,"original_source_commit":row["source_commit"],"declarations":row["declarations"],"archived_objects_used":0},indent=2))
save()
# Get original committed source and scripts from the exact historical checkout.
ref=row["source_commit"]
run("git","fetch","--depth=1","origin",ref)
assert command("git","rev-parse","FETCH_HEAD",text=True).strip()==ref
prefix="research/nightfall/formalization/shuffle"
raw=command("git","archive",ref,prefix,"lean-toolchain")
with tarfile.open(fileobj=io.BytesIO(raw)) as t:
    t.extractall(work,filter="data")
src=work/prefix
assert (work/"lean-toolchain").read_text()==(root/"lean-toolchain").read_text()
sources={}
def add(p, origin, replace=False):
    if p.suffix!=".lean":return
    name=p.stem
    if name in sources and sources[name].read_bytes()!=p.read_bytes() and not replace:
        raise RuntimeError("ambiguous source module "+name+" from "+str(p))
    sources[name]=p
    provenance[name]={"origin":origin,"sha256":sha(p.read_bytes())}
for p in sorted(src.glob("*.lean")):add(p,{"commit":ref,"path":str(p.relative_to(work))})
def artifact(a):
    base="/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(a)
    meta=json.loads(api(base)); assert meta["id"]==a and not meta["expired"]
    digest=meta["digest"]; assert re.fullmatch(r"sha256:[0-9a-f]{64}",digest)
    data=api(base+"/zip");assert sha(data)==digest[7:],a
    dest=work/str(a);dest.mkdir()
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for n in z.namelist():
            q=P.PurePosixPath(n)
            assert not q.is_absolute() and ".." not in q.parts
            if q.suffix==".lean" or q.name=="plan.json":
                p=dest.joinpath(*q.parts);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(n))
    (out/("artifact-"+str(a)+".json")).write_text(json.dumps(meta,indent=2))
    return dest
def unique(d,n):
    xs=list(d.rglob(n));assert len(xs)==1,(str(d),n,[str(x) for x in xs]);return xs[0]
def add_archive(d,exclude=()):
    for p in sorted(d.rglob("*.lean")):
        if p.name not in exclude:add(p,{"artifact":d.name,"path":str(p.relative_to(d))})
def split(script,source,tag):
    dest=work/tag;dest.mkdir()
    run(sys.executable,str(script),"split",str(source),str(dest))
    for p in sorted(dest.glob("*.lean")):
        add(p,{"deterministic_split":str(script.relative_to(work)),"script_sha256":sha(script.read_bytes()),"input_sha256":sha(source.read_bytes()),"input":str(source.relative_to(work))})
def bounded(k):
    d=artifact({4:15354540457,5:15355106679}[k]);source=unique(d,"Strengthened.lean")
    split(src/"bounded_shards.py",source,"bounded-split")
def lower(k):
    d=artifact({2:15353146079,3:15353220852,4:15352149844,5:15357050683}[k]);add_archive(d)
if i==3:
    bounded(4);lower(4);add_archive(artifact(15353988393))
elif i==4:
    bounded(5);lower(5)
elif 5<=i<=8:
    k=i-3
    d=artifact({2:15352918959,3:15352514335,4:15353421796,5:15353911599}[k])
    add_archive(d,("Upper.lean",))
    split(src/"sat/pair_shards.py",unique(d,"Upper.lean"),"pair-split")
elif 9<=i<=11:lower(i-7)
elif i in (12,13):bounded(i-8)
elif i in (14,15):
    k=i-10
    d=artifact({4:15355681535,5:15356168019}[k])
    # The original source is split deterministically; the already archived,
    # corrected terminal is authoritative. No new proof search is performed.
    add_archive(d,("Upper.lean","ClassTerminal.lean"))
    # Existing generated shard sources may be included in the archive.
    split(src/"sat/classification_shards.py",unique(d,"Upper.lean"),"class-split")
    t=artifact({4:15356746755,5:15356856749}[k])
    p=unique(t,"ClassTerminal.lean")
    add(p,{"artifact":t.name,"path":str(p.relative_to(t))},replace=True)
elif 16<=i<=24:
    a=[15353284132,15354106712,15354435489,15353743030,15354022292,15354226264,15353219769,15353274544,15353877507][i-16]
    add_archive(artifact(a))
elif i in (26,27):
    add_archive(artifact(15357273001))
# Locate real declaration definitions, not merely #print axioms mentions.
roots=set()
for n in row["declarations"]:
    short=n.rsplit(".",1)[-1]
    pat=re.compile(r"\b(?:theorem|lemma|def|abbrev|opaque|instance|structure|inductive)\s+(?:[A-Za-z_][\w']*\.)*"+re.escape(short)+r"(?![\w'])")
    hits=[m for m,p in sources.items() if pat.search(p.read_text(encoding="utf-8-sig"))]
    if len(hits)!=1:raise RuntimeError("endpoint source ambiguous or missing: "+n+" "+repr(hits))
    roots.add(hits[0])
for m,p in sources.items():shutil.copyfile(p,project/(m+".lean"))
save()
unit={"id":"shuffle-v24-"+str(i),"directory":"research/nightfall/shuffle-v24-fresh","modules":sorted(roots),"declarations":row["declarations"]}
(out/"replay-unit.json").write_text(json.dumps(unit,indent=2))
# Existing repository compiler: isolated new object directory, leanchecker for
# every imported source module, endpoint-specific standard-axiom audit.
run(sys.executable,str(root/"scripts/nightfall_source_replay.py"),"--unit",json.dumps(unit),"--out",str(out/"kernel"))
(out/"pass.json").write_text(json.dumps({"index":i,"coverage_id":"shuffle-v2-4","manuscript_sha256":inventory["manuscript_sha256"],"declarations":row["declarations"],"archived_objects_used":0},indent=2))
