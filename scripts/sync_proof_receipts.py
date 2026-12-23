#!/usr/bin/env python3
"""Read-only Lean receipt discovery; never runs Lean or executes historical code.

Only successful own-repository jobs with a named audit, an observed checkout
commit and actual Lean axiom output are admitted. Unresolved cases stay leads.
The public feed is updated by a separate data-branch-only workflow.
"""
import argparse
import ast
import base64
import hashlib
import io
import zipfile
import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.error
import urllib.parse
import urllib.request

SCHEMA = "nightfall.proof-receipt-index.v1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile(r"[0-9a-f]{40}\Z")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")
ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
STAMP = re.compile(r"^\d{4}-\d\d-\d\dT\S+Z ")
AX = re.compile(r"^'([^'\n]+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", re.M)
CHECKER = re.compile(r"^(\S+\.json)\s+(\S+)\s+ACCEPT_STANDARD_AXIOMS\s+(\[[^\n]*\])$", re.M)
GATE = re.compile(r"(?:audit.*(?:axiom|declaration|theorem|signature)|(?:axiom|declaration|theorem|signature).*audit|named.*(?:check|kernel|replay)|kernel.*(?:check|replay)|leanchecker|exact theorem type)", re.I)
DATA_BRANCH = "proof-receipt-data"
DATA_FILE = "proof-receipts-live.json"
INDEX_MAX_BYTES = 64_000_000
ROOT = Path(__file__).resolve().parents[1]

def require(v, message):
    if not v:
        raise ValueError(message)

def lines(log):
    # GitHub prints shell source with ANSI cyan; never treat those commands
    # (including literal #print/echo expressions) as compiler output.
    return [STAMP.sub("", line.lstrip("\ufeff")) for line in log.splitlines()
            if not ANSI.search(line)]

def reports(log):
    text = "\n".join(lines(log))
    found = {}
    for m in AX.finditer(text):
        n = m[1]
        deps = {v.strip() for v in (m[3] or "").split(",") if v.strip()}
        found.setdefault(n, set()).add(tuple(sorted(deps)))
    for m in CHECKER.finditer(text):
        try:
            vals = ast.literal_eval(m[3])
            if not isinstance(vals, list) or not all(isinstance(x, str) for x in vals):
                continue
            found.setdefault(m[2], set()).add(tuple(sorted(set(vals))))
        except (ValueError, SyntaxError):
            continue
    return {n: list(next(iter(v))) for n,v in found.items()
            if NAME.fullmatch(n) and len(v)==1 and set(next(iter(v))) <= STANDARD}

def checkout(log):
    data = lines(log)
    heads = {data[i+1].strip() for i,v in enumerate(data[:-1])
             if re.search(r"/git log -1 --format=%H\s*$",v)
             and SHA.fullmatch(data[i+1].strip())}
    return next(iter(heads)) if len(heads)==1 else None

def gates(job):
    return [s["name"] for s in job.get("steps",[]) if s.get("conclusion")=="success"
            and GATE.search(s.get("name",""))]

def git(*args):
    return subprocess.check_output(["git","-C",str(ROOT),*args],stderr=subprocess.PIPE)

def ensure_commit(head):
    try:
        git("cat-file","-e",head+"^{commit}")
    except subprocess.CalledProcessError:
        git("fetch","--no-tags","--depth=1","origin",head)
    require(git("rev-parse",head).decode().strip()==head,"checkout SHA mismatch")

def strip_comments(text):
    # Nested Lean block comments; retain line numbers. String literals are
    # not a supported declaration grammar; ambiguous matches remain leads.
    depth=0; out=[]; i=0
    while i<len(text):
        if text.startswith("/-",i):
            depth+=1; out.extend("  "); i+=2
        elif depth and text.startswith("-/",i):
            depth-=1; out.extend("  "); i+=2
        elif not depth and text.startswith("--",i):
            j=text.find("\n",i); j=len(text) if j<0 else j
            out.extend(" "*(j-i)); i=j
        else:
            out.append(text[i] if not depth or text[i]=="\n" else " "); i+=1
    return "".join(out)

def source_decls(text):
    ns=[]; sections=[]; found=[]
    for number,line in enumerate(strip_comments(text).splitlines(),1):
        m=re.match(r"^\s*namespace\s+([A-Za-z_][\w'.]*)\s*$",line)
        if m:
            ns.append(m[1]); sections.append(("namespace",m[1])); continue
        m=re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z_][\w'.]*))?\s*$",line)
        if m:
            sections.append(("section",m[1])); continue
        m=re.match(r"^\s*end(?:\s+([A-Za-z_][\w'.]*))?\s*$",line)
        if m and sections:
            kind,name=sections[-1]
            if m[1] is None or m[1]==name or (name and m[1]==name.split(".")[-1]):
                sections.pop()
                if kind=="namespace": ns.pop()
            continue
        m=re.match(r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:noncomputable|protected)\s+)*(?:theorem|lemma|def|opaque|abbrev)\s+([A-Za-z_][\w'.]*)\b",line)
        if m:
            raw=m[1]
            if raw.startswith("_root_."): name=raw[7:]
            else: name=".".join(ns+[raw])
            found.append((name,number))
    return found

def locate(head, names):
    # Search only exact historical Git objects, not current main or PR code.
    suffixes=sorted({n.split(".")[-1] for n in names})
    if not suffixes: return {}
    pattern=r"(^|[[:space:]])(theorem|lemma|def|opaque|abbrev)[[:space:]]+([A-Za-z0-9_'.]+\.)?("+"|".join(re.escape(x) for x in suffixes)+r")([^A-Za-z0-9_']|$)"
    try:
        raw=git("grep","-l","-E",pattern,head,"--","*.lean").decode()
    except subprocess.CalledProcessError as exc:
        if exc.returncode==1:return {}
        raise
    matches={n:[] for n in names}
    for item in raw.splitlines():
        path=item.split(":",1)[1]
        if not path.startswith("research/") or ".." in Path(path).parts:continue
        data=git("show",head+":"+path).decode()
        for name,line in source_decls(data):
            if name in matches:
                blob=git("rev-parse",head+":"+path).decode().strip()
                matches[name].append((path,blob,line))
    return {n:v[0] for n,v in matches.items() if len(v)==1}

def key(row):
    return tuple(row[k] for k in ("run","job","head","path","blob","declaration"))

def validate(data):
    require(data.get("schema")==SCHEMA,"unexpected feed schema")
    keys=set()
    for r in data["records"]:
        require(all(isinstance(r.get(k),int) and r[k]>0 for k in ("run","job","line","attempt")),"bad receipt IDs")
        require(SHA.fullmatch(r["head"]) and SHA.fullmatch(r["run_head"]) and SHA.fullmatch(r["blob"]),"invalid source identity")
        require(r["path"].startswith("research/") and r["path"].endswith(".lean") and ".." not in Path(r["path"]).parts,"invalid source path")
        require(NAME.fullmatch(r["declaration"]) and set(r["axioms"])<=STANDARD and r["gate_steps"],"invalid named audit")
        require(key(r) not in keys,"duplicate receipt")
        keys.add(key(r))
    return keys

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kw):return None

class API:
    def __init__(self,repo,token):
        self.repo=repo; self.root="https://api.github.com/repos/"+repo
        self.headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
                      "X-GitHub-Api-Version":"2022-11-28","User-Agent":"nightfall-proof-receipts"}
        self.opener=urllib.request.build_opener(NoRedirect())
    def request(self,route,params=None,body=None,binary=False,raw_bytes=False,
                media_type=None,response_limit=None):
        url=self.root+route+("?" + urllib.parse.urlencode(params) if params else "")
        headers=dict(self.headers)
        if media_type is not None:headers["Accept"]=media_type
        if body is not None:headers["Content-Type"]="application/json"
        req=urllib.request.Request(url,headers=headers,data=json.dumps(body).encode() if body is not None else None,
                                   method="PUT" if body is not None else "GET")
        try:
            response=self.opener.open(req,timeout=45)
        except urllib.error.HTTPError as exc:
            if not binary or exc.code not in (301,302,303,307,308):raise
            url=exc.headers["Location"]
            require(urllib.parse.urlsplit(url).scheme=="https","non-HTTPS log redirect")
            # Do not forward the GitHub token to signed artifact/log hosts.
            response=urllib.request.urlopen(url,timeout=45)
        limit=response_limit if response_limit is not None else (20_000_000 if binary else 40_000_000)
        with response:
            raw=response.read(limit+1)
        require(len(raw)<=limit,"oversized response")
        return raw if raw_bytes else raw.decode(errors="replace") if binary else json.loads(raw)
    def pages(self,route,params,field):
        for page in range(1,11):
            d=self.request(route,{**params,"per_page":100,"page":page})
            require(d.get("total_count",0)<=1000,"API window exceeds 1000; split search")
            rows=d[field]; yield from rows
            if len(rows)<100:return
        raise ValueError("pagination exceeded safe bound")

def read_archive(api, artifact, run, job):
    """Validate archived bytes and associate them with one observed job.
    Archive contents are data only: no extraction, imports, or execution.
    """
    require(not artifact.get("expired"),"receipt artifact expired")
    require(artifact.get("workflow_run",{}).get("id")==run["id"],"artifact run mismatch")
    require(artifact.get("workflow_run",{}).get("head_sha")==run["head_sha"],"artifact head mismatch")
    created=artifact.get("created_at","")
    require(job.get("started_at","") <= created <= job.get("completed_at",""),"artifact outside job interval")
    raw=api.request("/actions/artifacts/"+str(artifact["id"])+"/zip",binary=True,raw_bytes=True)
    digest=hashlib.sha256(raw).hexdigest()
    require(artifact.get("digest")=="sha256:"+digest,"artifact digest missing or mismatched")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        files=[x for x in z.infolist() if not x.is_dir()]
        require(len(files)<=500 and sum(x.file_size for x in files)<=40_000_000,"oversized artifact expansion")
        require(all(not x.filename.startswith("/") and ".." not in Path(x.filename).parts for x in files),"unsafe artifact path")
        require(len({x.filename for x in files})==len(files),"duplicate archive names")
        return {x.filename:z.read(x) for x in files},digest

def asr_artifact(api,run,job,head,log):
    # ASR's cached endpoints are re-audited in the final successful job.
    # The final artifact carries the exact source SHA256 list and actual
    # compiler reports. Merely reading AXIOM CHECK PASS lines is insufficient.
    if not run.get("path","").startswith(".github/workflows/nightfall-adaptive-spectral-restoration.yml"):
        return {},None
    artifacts=[x for x in api.pages("/actions/runs/"+str(run["id"])+"/artifacts",{},"artifacts")
               if x["name"]=="adaptive-spectral-restoration-full-receipt" and not x.get("expired")]
    require(len(artifacts)==1,"ASR exact receipt artifact unavailable or ambiguous")
    a=artifacts[0]
    files,digest=read_archive(api,a,run,job)
    def one(name):
        rows=[v for k,v in files.items() if Path(k).name==name]
        require(len(rows)==1,"missing/ambiguous ASR artifact member "+name)
        return rows[0]
    require(one("commit.txt").decode().strip()==head,"ASR receipt checkout mismatch")
    lock=json.loads(git("show",head+":docs/lean-compiler-lock.json"))
    pin=git("show",head+":lean-toolchain").decode().strip()
    require(one("compiler.txt").decode().strip()==pin==lock["toolchain"],"ASR compiler pin mismatch")
    require(one("mathlib.txt").decode().strip()==lock["mathlib_commit"],"ASR mathlib pin mismatch")
    hashes={}
    for row in one("SHA256SUMS").decode().splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  (research/[^\n]+\.lean)",row)
        require(m and m[2] not in hashes,"invalid ASR source digest manifest")
        hashes[m[2]]=m[1]
    passes={m[1] for m in re.finditer(r"^([A-Za-z_][A-Za-z0-9_'.]*) AXIOM CHECK PASS$", "\n".join(lines(log)),re.M)}
    require(passes,"ASR named final audit markers absent")
    result={}
    for gate in gates(job):
        m=re.fullmatch(r"Audit (V4[A-Za-z0-9]+) exact declarations",gate)
        if not m:continue
        module=m[1]
        path="research/nightfall/formalization/structural_information/AdaptiveSpectralRestoration"+module+".lean"
        require(path in hashes,"ASR module missing from source manifest")
        src=git("show",head+":"+path)
        require(hashlib.sha256(src).hexdigest()==hashes[path],"ASR module source bytes differ")
        report=reports(one(module+"-compile.log").decode())
        kernel=one(module+"-kernel.log")
        require(kernel.strip() and b"sorryAx" not in kernel,"ASR missing/invalid kernel receipt log")
        decls=dict(source_decls(src.decode()))
        blob=git("rev-parse",head+":"+path).decode().strip()
        for name in sorted(set(report)&passes&set(decls)):
            require(name not in result,"ASR duplicate named location")
            result[name]=(report[name],path,blob,decls[name],gate)
    require(set(result)==passes,"ASR final named audit differs from validated artifact reports")
    return result,{"id":a["id"],"sha256":digest,"toolchain":pin,"mathlib_commit":lock["mathlib_commit"]}

def ingest(api,data,runs,max_jobs,retry_unresolved=False):
    existing=validate(data); scanned=set(data.get("scanned_jobs",[]))
    unresolved={str(x["job"]):x for x in data.get("unresolved",[])}
    counts={"jobs_read":0,"added":0,"unresolved":0,"budget_exhausted":False}
    for run in runs:
        if (run.get("head_repository") or {}).get("full_name")!=api.repo:continue
        if run.get("status")!="completed" or not SHA.fullmatch(run.get("head_sha","")):continue
        if not re.search(r"lean|kernel|proof|certif|formal",run.get("name",""),re.I):continue
        if not run.get("path","").startswith(".github/workflows/nightfall-"):continue
        for job in api.pages("/actions/runs/"+str(run["id"])+"/jobs",{"filter":"all"},"jobs"):
            jid=job["id"]; step=gates(job)
            if jid in scanned or (str(jid) in unresolved and not retry_unresolved) or job.get("conclusion")!="success" or not step:continue
            if counts["jobs_read"]>=max_jobs:
                counts["budget_exhausted"]=True; break
            counts["jobs_read"]+=1
            try:
                log=api.request("/actions/jobs/"+str(jid)+"/logs",binary=True)
                names=reports(log); head=checkout(log)
                require(head,"no unique observed checkout commit")
                if head!=run["head_sha"]:
                    meta=api.request("/commits/"+head)
                    require(run["head_sha"] in {p["sha"] for p in meta["parents"]},"checkout not tied to run head")
                ensure_commit(head)
                artifact=None; artifact_error=None; detailed={}
                try:
                    detailed,artifact=asr_artifact(api,run,job,head,log)
                except (ValueError,OSError,KeyError,zipfile.BadZipFile,subprocess.CalledProcessError) as exc:
                    artifact_error=str(exc)
                require(names or detailed,"no unambiguous named output; "+(artifact_error or "artifact-only or cached report needs adapter"))
                locations=locate(head,{n:v for n,v in names.items() if n not in detailed})
                for n,(deps,path,blob,line,gate) in detailed.items():
                    if n in names: require(names[n]==deps,"artifact and job report conflict")
                    names[n]=deps;locations[n]=(path,blob,line)
                for name,(path,blob,line) in sorted(locations.items()):
                    row={"run":run["id"],"job":jid,"attempt":job.get("run_attempt") or run.get("run_attempt") or 1,
                         "workflow":run["name"],"run_head":run["head_sha"],"head":head,
                         "path":path,"blob":blob,"line":line,"declaration":name,"axioms":names[name],
                         "gate_steps":step,"kind":"observed-named-ci-report","source_binding":"exact checkout; unique declaration line",
                         "evidence":"GitHub job log; named standard-axiom output and successful audit",
                         "date":(job.get("completed_at") or run.get("updated_at",""))[:10]}
                    if name in detailed:
                        row["artifact"]=artifact
                        row["gate_steps"]=[detailed[name][4]]
                        row["evidence"]="Original successful named audit and digest-verified compiler/kernel artifact (may reuse certified objects)"
                    if key(row) not in existing:
                        data["records"].append(row);existing.add(key(row));counts["added"]+=1
                missing=sorted(set(names)-set(locations))
                if missing:raise ValueError("Unresolved exact declaration locations: "+", ".join(missing))
                if artifact_error:raise ValueError("Partial named log evidence; archive adapter unresolved: "+artifact_error)
                scanned.add(jid);unresolved.pop(str(jid),None)
            except (ValueError, OSError, subprocess.CalledProcessError, KeyError) as exc:
                # Do not consume a job with missing/expired log or source.
                # Revisit in future bounded scans; retain the unresolved lead.
                unresolved[str(jid)]={"run":run["id"],"job":jid,"run_head":run["head_sha"],
                    "workflow":run["name"],"reason":str(exc)[:1000]}
        if counts["budget_exhausted"]:break
    data["records"].sort(key=lambda r:(r["run"],r["job"],r["declaration"]))
    data["scanned_jobs"]=sorted(scanned)
    data["unresolved"]=sorted(unresolved.values(),key=lambda x:x["job"])
    counts["unresolved"]=len(unresolved)
    validate(data)
    return counts

# Only a small manifest is mutable at the data branch tip. Record chunks
# are immutable and append-only; scan state is separately replaced.
MANIFEST = "proof-receipts-manifest.json"
MANIFEST_SCHEMA = "nightfall.proof-receipt-shards.v1"
CHUNK_LIMIT = 750_000
MANIFEST_LIMIT = 900_000
MAX_CHUNKS = 2_500
KIND_DIR = {"records":"proof-receipt-batches", "scanned_jobs":"proof-receipt-state",
            "unresolved":"proof-receipt-state"}
DIGEST = re.compile(r"[0-9a-f]{64}\Z")

def json_bytes(obj):
    return (json.dumps(obj, ensure_ascii=False, separators=(",", ":"))+"\n").encode()

def chunk_path(kind,digest):
    require(kind in KIND_DIR and isinstance(digest,str) and DIGEST.fullmatch(digest),
            "invalid receipt shard identity")
    return f"{KIND_DIR[kind]}/{kind}-{digest}.json"

def chunks(kind,rows):
    parts=[]; size=3  # [ ] and newline
    for row in rows:
        encoded=json_bytes(row).removesuffix(b"\n")
        require(len(encoded)+3<=CHUNK_LIMIT,"individual receipt row exceeds shard cap")
        if parts and size+len(encoded)+1>CHUNK_LIMIT:
            yield b"["+b",".join(parts)+b"]\n",len(parts)
            parts=[];size=3
        size+=len(encoded)+(1 if parts else 0);parts.append(encoded)
    if parts:yield b"["+b",".join(parts)+b"]\n",len(parts)

def chunk_descriptor(kind,raw,count):
    digest=hashlib.sha256(raw).hexdigest()
    return {"path":chunk_path(kind,digest),"sha256":digest,"bytes":len(raw),"count":count}

def validate_descriptor(kind,row):
    require(isinstance(row,dict) and row.get("path")==chunk_path(kind,row.get("sha256")),
            "receipt shard path mismatch")
    require(type(row.get("bytes")) is int and 0<row["bytes"]<=CHUNK_LIMIT and
            type(row.get("count")) is int and row["count"]>0,"invalid receipt shard bounds")

def read_manifest(raw):
    m=json.loads(raw)
    require(isinstance(m,dict) and m.get("schema")==MANIFEST_SCHEMA,"wrong shard manifest schema")
    require(isinstance(m.get("shards"),dict) and set(m["shards"])==set(KIND_DIR),"wrong shard kinds")
    require(isinstance(m.get("summary"),dict) and isinstance(m.get("last_scan"),dict),
            "invalid public manifest summary")
    all_paths=set()
    for kind, descriptors in m["shards"].items():
        require(isinstance(descriptors,list),"invalid receipt shard collection")
        for row in descriptors:
            validate_descriptor(kind,row)
            require(row["path"] not in all_paths,"duplicate receipt shard")
            all_paths.add(row["path"])
    require(len(all_paths)<=MAX_CHUNKS,"too many receipt shards")
    return m

def snapshot_summary(data):
    rows=data["records"]
    recent={}
    for row in sorted(rows,key=lambda v:(v["run"],v["job"],v["attempt"]),reverse=True):
        k=(row["blob"],row["declaration"])
        if k not in recent:
            recent[k]={key:row[key] for key in (
                "blob","declaration","head","path","run","job","line","date","workflow","kind","axioms","gate_steps","artifact") if key in row}
            if len(recent)==120:break
    return {"count":len(rows),"unique":len({(r["blob"],r["declaration"]) for r in rows}),
            "unresolved":len(data.get("unresolved",[])),"rows":list(recent.values())}

class DataStore:
    """Bare, isolated Git view of exactly one data-branch revision."""
    def __init__(self,directory,remote,token=""):
        self.root=directory
        self.env=dict(os.environ)
        self.env.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_AUTHOR_NAME="github-actions[bot]",GIT_COMMITTER_NAME="github-actions[bot]",
                        GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
                        GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
        for name in ("GIT_DIR","GIT_WORK_TREE","GIT_INDEX_FILE","GIT_OBJECT_DIRECTORY","GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            self.env.pop(name,None)
        for name in list(self.env):
            if name.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")) or name in {"GIT_CONFIG_COUNT","GIT_CONFIG_PARAMETERS"}:
                self.env.pop(name,None)
        if token:
            require(remote=="https://github.com/d3lefts/d3lefts.git","unexpected authenticated data remote")
            cred=base64.b64encode(("x-access-token:"+token).encode()).decode("ascii")
            self.env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0=f"http.{remote}.extraheader",
                            GIT_CONFIG_VALUE_0="Authorization: Basic "+cred)
        self.g("init","--bare","--quiet")
        self.g("remote","add","origin",remote)
        self.g("fetch","--quiet","--depth=1","--no-tags","--no-recurse-submodules","origin","refs/heads/"+DATA_BRANCH)
        self.head=self.g("rev-parse","FETCH_HEAD").decode().strip()
        require(SHA.fullmatch(self.head),"invalid pinned data branch commit")
        self.prior=None
        self.old_records=None
        self.state_paths=set()

    def g(self,*args,data=None):
        return subprocess.run(["git","-C",str(self.root),*args],input=data,check=True,
                              stdout=subprocess.PIPE,env=self.env).stdout

    def read(self,path,cap):
        obj=self.head+":"+path
        size=int(self.g("cat-file","-s",obj))
        require(0<size<=cap,"receipt data exceeds file cap: "+path)
        raw=self.g("cat-file","blob",obj)
        require(len(raw)==size,"receipt data size changed")
        return raw

    def load(self):
        manifest_exists=bool(self.g("ls-tree",self.head,"--",MANIFEST).strip())
        if not manifest_exists:
            # One-time migration reads the existing blob, leaving it frozen in place.
            data=json.loads(self.read(DATA_FILE,INDEX_MAX_BYTES))
        else:
            self.prior=read_manifest(self.read(MANIFEST,MANIFEST_LIMIT))
            data={"schema":SCHEMA,"policy":self.prior.get("policy",""),"last_scan":self.prior["last_scan"]}
            for kind, refs in self.prior["shards"].items():
                target=data[kind]=[]
                for ref in refs:
                    raw=self.read(ref["path"],ref["bytes"])
                    require(len(raw)==ref["bytes"] and hashlib.sha256(raw).hexdigest()==ref["sha256"],
                            "receipt shard digest mismatch")
                    arr=json.loads(raw)
                    require(isinstance(arr,list) and len(arr)==ref["count"],"receipt shard count mismatch")
                    target.extend(arr)
                    if kind!="records":self.state_paths.add(ref["path"])
            recorded=self.prior["summary"]
            require(len(data["records"])==recorded.get("count") and
                    len(data["unresolved"])==recorded.get("unresolved"),"receipt summary count mismatch")
        require(isinstance(data,dict),"invalid receipt index document")
        validate(data)
        require(isinstance(data.get("scanned_jobs"),list) and isinstance(data.get("unresolved"),list),"invalid receipt scan state")
        # Hash immutable rows because ingest normalizes ordering but must not rewrite history.
        self.old_records={key(r):hashlib.sha256(json_bytes(r)).digest() for r in data["records"]}
        return data

    def stage(self,path,raw):
        blob=self.g("hash-object","-w","--stdin",data=raw).decode().strip()
        self.g("update-index","--add","--cacheinfo","100644,"+blob+","+path)

    def publish(self,data):
        require(self.old_records is not None,"receipt index not read before write")
        validate(data)
        prior=self.prior["shards"]["records"] if self.prior else []
        old=dict(self.old_records)
        appended=[]
        for row in data["records"]:
            previous=old.pop(key(row),None)
            if previous is not None:
                require(previous==hashlib.sha256(json_bytes(row)).digest(),"attempted rewrite of an existing receipt")
            if not self.prior or previous is None:appended.append(row)
        require(not old,"attempted deletion of an existing receipt")
        self.g("read-tree",self.head)
        index={"records":list(prior),"scanned_jobs":[],"unresolved":[]}
        for kind, source in (("records",appended),("scanned_jobs",data["scanned_jobs"]),("unresolved",data["unresolved"])):
            for raw,n in chunks(kind,source):
                ref=chunk_descriptor(kind,raw,n)
                index[kind].append(ref)
                self.stage(ref["path"],raw)
        after={row["path"] for kind in ("scanned_jobs","unresolved") for row in index[kind]}
        for obsolete in sorted(self.state_paths-after):
            self.g("update-index","--index-info",data=f"0 {'0'*40}\t{obsolete}\n".encode())
        manifest={"schema":MANIFEST_SCHEMA,"policy":data.get("policy",""),"last_scan":data["last_scan"],
                  "shards":index,"summary":snapshot_summary(data)}
        raw=json_bytes(manifest)
        require(len(raw)<=MANIFEST_LIMIT,"receipt manifest exceeds cap")
        read_manifest(raw)
        self.stage(MANIFEST,raw)
        tree=self.g("write-tree").decode().strip()
        # Ref update is a single normal fast-forward of the exact parent we read.
        # Concurrent changes reject the push rather than dropping another writer's receipts.
        commit=self.g("commit-tree",tree,"-p",self.head,"-m","Append verified named Lean receipt batches").decode().strip()
        self.g("push","--quiet","origin",f"{commit}:refs/heads/{DATA_BRANCH}")
        return commit

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--days",type=int,default=2)
    p.add_argument("--run",type=int,action="append",default=[])
    p.add_argument("--max-jobs",type=int,default=160)
    p.add_argument("--write",action="store_true")
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    require(1<=a.days<=30 and 1<=a.max_jobs<=500,"unsafe scan bounds")
    repo=os.environ["GITHUB_REPOSITORY"]; require(repo=="d3lefts/d3lefts","wrong repository")
    api=API(repo,os.environ["GH_TOKEN"])
    with tempfile.TemporaryDirectory(prefix="nightfall-receipt-data-") as directory:
        store=DataStore(directory,"https://github.com/d3lefts/d3lefts.git",os.environ["GH_TOKEN"])
        sync(a,api,store)

def sync(a,api,store):
    data=store.load()
    now=dt.datetime.now(dt.timezone.utc)
    def runs():
        if a.run:
            for rid in sorted(set(a.run)):yield api.request("/actions/runs/"+str(rid))
        else:
            for i in range(a.days-1,-1,-1):
                day=(now.date()-dt.timedelta(days=i)).isoformat()
                yield from api.pages("/actions/runs",{"created":day,"status":"completed"},"workflow_runs")
    stats=ingest(api,data,runs(),a.max_jobs,retry_unresolved=bool(a.run))
    data["last_scan"]={"utc":now.isoformat(),"days":a.days,"explicit_runs":a.run,**stats}
    encoded=(json.dumps(data,ensure_ascii=False,indent=2)+"\n").encode()
    if a.output:a.output.write_bytes(encoded)
    print(json.dumps(stats,indent=2),flush=True)
    if a.write:
        print("Published data-branch commit "+store.publish(data),flush=True)
    if stats["budget_exhausted"]:raise SystemExit("Scan budget exhausted; earlier verified rows retained; run again")

if __name__=="__main__":main()
