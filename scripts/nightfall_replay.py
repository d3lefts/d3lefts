#!/usr/bin/env python3
"""Shared source-only replay on the existing pinned GitHub Lean installation.

One unit = ordered dependency modules + named endpoints. No generated Lake
project, private runner, custom compiler, or receipt boilerplate.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from nightfall_e2e import named_evidence, validate

def replay(unit, out, root, mathlib):
    validate({"schema":"nightfall-e2e/v1","manuscript":"replay","units":[unit]})
    out.mkdir(parents=True, exist_ok=True)
    sha = subprocess.check_output(["git","rev-parse","HEAD"], cwd=root, text=True).strip()
    print(sha, flush=True)
    (out/"commit.txt").write_text(sha+"\n")
    lock = json.loads((root/"docs/lean-compiler-lock.json").read_text())
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    def run(args, logfile, *, env=env):
        result = subprocess.run(args, cwd=mathlib, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=900)
        (out/logfile).write_text(result.stdout)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise RuntimeError(f"{logfile}: exit {result.returncode}")
        return result.stdout
    version = run(["lean","--version"],"lean-version.txt")
    if lock["lean_source_commit"] not in version:
        raise RuntimeError("wrong compiler source")
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib,text=True).strip() != lock["mathlib_commit"]:
        raise RuntimeError("wrong Mathlib source")
    # Isolate manuscript build objects from the shared dependency cache; never
    # mutate Mathlib's cached build tree or publish candidate .olean files to it.
    with tempfile.TemporaryDirectory(prefix="nightfall-replay-") as tmp:
        work = Path(tmp)
        build = work/"build"
        build.mkdir()
        lean_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],
                                            cwd=mathlib,text=True).strip()
        env = dict(env, LEAN_PATH=str(build)+os.pathsep+lean_path)
        import hashlib
        hashes = {}
        for module in unit["modules"]:
            source = root/unit["directory"]/(module+".lean")
            target = work/(module+".lean")
            shutil.copyfile(source,target)
            hashes[str(source.relative_to(root))] = hashlib.sha256(target.read_bytes()).hexdigest()
        (out/"source-sha256.json").write_text(json.dumps(hashes,indent=2)+"\n")
        for module in unit["modules"]:
            run(["lean","--root="+str(work),"-o",str(build/(module+".olean")),
                 str(work/(module+".lean"))],module+".compile.log",env=env)
        for module in unit["modules"]:
            run(["leanchecker","-v",module],module+".kernel.log",env=env)
        audit = work/"NightfallNamedAudit.lean"
        audit.write_text("\n".join(["import "+m for m in unit["modules"]]+
                                  ["#print axioms "+n for n in unit["declarations"]])+"\n")
        log = run(["lean","--root="+str(work),str(audit)],"named-axioms.log",env=env)
        for name in unit["declarations"]:
            if not named_evidence(log,name):
                raise RuntimeError("missing or forbidden named axiom output: "+name)

if __name__ == "__main__":
    replay(json.loads(os.environ["E2E_UNIT"]),Path(sys.argv[1]).resolve(),
           Path.cwd(),Path("/tmp/mathlib4"))
