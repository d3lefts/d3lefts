#!/usr/bin/env python3
"""Direct manuscript Lean build, using only the shared pinned GitHub runtime."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from nightfall_e2e import validate, named_evidence, module_source

def checked(cmd, cwd, log):
    with log.open("w") as out:
        p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, bufsize=1)
        for line in p.stdout:
            print(line, end="", flush=True)
            out.write(line)
        if p.wait() != 0:
            raise RuntimeError("Lean command failed: " + " ".join(cmd))
    if re.search(r"\bdeclaration uses ['‘]sorry|sorryAx", log.read_text()):
        raise RuntimeError("Admitted proof in " + str(log))

def run(unit, root, workspace, out):
    validate({"schema":"nightfall-e2e/v1","manuscript":"direct","units":[unit]})
    root, workspace, out = root.resolve(), workspace.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    head = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("source commit differs from workflow event")
    print(head, flush=True)
    lock = json.loads((root/"docs/lean-compiler-lock.json").read_text())
    pin = subprocess.check_output(["git","-C",str(workspace),"rev-parse","HEAD"],text=True).strip()
    if pin != lock["mathlib_commit"]:
        raise ValueError("Mathlib pin mismatch")
    version = subprocess.check_output(["lake","env","lean","--version"],cwd=workspace,text=True)
    print(version, end="", flush=True)
    if lock["lean_source_commit"] not in version:
        raise ValueError("Lean pin mismatch")
    if (workspace/"lean-toolchain").read_text().strip() != lock["toolchain"]:
        raise ValueError("Mathlib toolchain mismatch")
    (out/"commit.txt").write_text(head+"\n")
    (out/"lean-version.txt").write_text(version)
    (out/"mathlib-commit.txt").write_text(pin+"\n")
    lib = workspace/".lake/build/lib/lean"
    hashes = {}
    for module in unit["modules"]:
        rel = Path(*module.split(".")).with_suffix(".lean")
        src = module_source(root/unit["directory"], module)
        dst = workspace/rel
        obj = (lib/rel).with_suffix(".olean")
        if dst.exists() or obj.exists():
            raise ValueError("refusing to shadow existing library module "+module)
        if not src.is_file() or not src.resolve().is_relative_to(root):
            raise ValueError("missing or out-of-tree Lean module "+module)
        data = src.read_bytes()
        hashes[str(src.relative_to(root))] = hashlib.sha256(data).hexdigest()
        dst.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        (out/"sources.json").write_text(json.dumps(hashes,indent=2)+"\n")
        checked(["lake","env","lean","-o",str(obj),str(rel)],workspace,out/(module+".build.log"))
    for module in unit["modules"]:
        checked(["lake","env","leanchecker","-v",module],workspace,out/(module+".kernel.log"))
    audit = workspace/"NightfallDirectAudit.lean"
    if audit.exists():
        raise ValueError("audit module collision")
    audit.write_text("".join("import "+m+"\n" for m in unit["modules"]) +
                     "\n".join("#print axioms "+n for n in unit["declarations"])+"\n")
    checked(["lake","env","lean",str(audit)],workspace,out/"named-axioms.log")
    log = (out/"named-axioms.log").read_text()
    missing = [n for n in unit["declarations"] if not named_evidence(log,n)]
    if missing:
        raise ValueError("Missing standard-axiom proof evidence: "+", ".join(missing))
    print("PASS: exact pinned kernel replay and named axiom audit",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--unit",required=True)
    p.add_argument("--root",type=Path,default=Path.cwd())
    p.add_argument("--workspace",type=Path,default=Path("/tmp/mathlib4"))
    p.add_argument("--out",type=Path,required=True)
    args=p.parse_args()
    if os.environ.get("GITHUB_ACTIONS")!="true" or os.environ.get("RUNNER_ENVIRONMENT")!="github-hosted":
        p.error("GitHub-hosted Lean runner only")
    run(json.loads(args.unit),args.root,args.workspace,args.out)
