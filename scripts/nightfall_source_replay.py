#!/usr/bin/env python3
"""Compile a manuscript's plain Lean modules in one pinned GitHub runner.
No generated Lake projects, custom runners, or local compiler installation.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from nightfall_e2e import named_evidence, validate, git


def replay(unit, evidence, workspace, root):
    validate({"schema": "nightfall-e2e/v1", "manuscript": "source replay", "units": [unit]})
    if "modules" not in unit:
        raise ValueError("source-only runner requires modules")
    evidence.mkdir(parents=True, exist_ok=True)
    lock = json.loads((root / "docs/lean-compiler-lock.json").read_text())
    head = git("rev-parse", "HEAD")
    print(head, flush=True)
    (evidence / "commit.txt").write_text(head + "\n")
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version, end="", flush=True)
    if lock["lean_source_commit"] not in version:
        raise RuntimeError("wrong Lean compiler")
    if subprocess.check_output(["git", "-C", str(workspace), "rev-parse", "HEAD"], text=True).strip() != lock["mathlib_commit"]:
        raise RuntimeError("wrong Mathlib source")
    (evidence / "lean-version.txt").write_text(version)
    (evidence / "unit.json").write_text(json.dumps(unit, indent=2) + "\n")
    # Keep our proof objects outside the cached Mathlib tree. Every new source
    # is compiled, and every module is independently kernel-replayed.
    with tempfile.TemporaryDirectory(prefix="nightfall-source-") as tmp:
        tmp = Path(tmp)
        src, obj = tmp / "src", tmp / "obj"
        src.mkdir()
        obj.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(obj) + os.pathsep + subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True).strip()
        env["LEAN_NUM_THREADS"] = "1"
        def run(label, cmd):
            print("=== " + label + " ===", flush=True)
            with (evidence / (label + ".log")).open("w") as log:
                p = subprocess.Popen(cmd, cwd=src, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                for line in p.stdout:
                    print(line, end="", flush=True)
                    log.write(line)
                if p.wait():
                    raise RuntimeError(label + " failed; see exact compiler diagnostic")
            return (evidence / (label + ".log")).read_text()
        for module in unit["modules"]:
            rel = Path(*module.split("."))
            source = src / rel.with_suffix(".lean")
            target = obj / rel.with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / unit["directory"] / "project" / rel.with_suffix(".lean"), source)
            run(module + "-compile", ["lean", "-o", str(target), str(source)])
            run(module + "-kernel", ["leanchecker", "-v", module])
        audit = src / "NightfallNamedAudit.lean"
        audit.write_text("".join("import " + m + "\n" for m in unit["modules"]) +
                         "".join("#print axioms " + n + "\n" for n in unit["declarations"]))
        log = run("named-axioms", ["lean", str(audit)])
        missing = [n for n in unit["declarations"] if not named_evidence(log, n)]
        if missing:
            raise RuntimeError("Missing or nonstandard axiom evidence: " + ", ".join(missing))
        print("PASS: source-only kernel replay and named axiom audit", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--unit", required=True, help="JSON unit object")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workspace", default="/tmp/mathlib4", type=Path)
    args = p.parse_args()
    replay(json.loads(args.unit), args.out.resolve(), args.workspace.resolve(), Path.cwd())
