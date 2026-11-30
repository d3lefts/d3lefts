#!/usr/bin/env python3
"""Compile a manuscript's plain Lean modules in one pinned GitHub runner.
No generated Lake projects, custom runners, or local compiler installation.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from nightfall_e2e import named_evidence, validate, git, statement_identity


def local_imports(source):
    """Read plain Lean header imports, excluding nested comments."""
    raw = source.read_text(encoding="utf-8-sig")
    # Strip comments without joining tokens or changing line boundaries.
    out, i, depth = [], 0, 0
    while i < len(raw):
        if raw.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and raw.startswith("-/", i):
            depth -= 1
            out.append(" ")
            i += 2
        elif depth:
            out.append("\n" if raw[i] == "\n" else " ")
            i += 1
        elif raw.startswith("--", i):
            end = raw.find("\n", i)
            i = len(raw) if end == -1 else end
        else:
            out.append(raw[i])
            i += 1
    names = []
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)", line)
        if not match:
            break
        names.extend(n for n in match.group(1).split()
                     if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", n))
    return names


def dependency_order(project, roots):
    """Automatically include all local transitive imports; Mathlib stays pinned."""
    order, done, visiting = [], set(), set()

    def visit(module):
        if module in done:
            return
        if module in visiting:
            raise ValueError("Cyclic local Lean imports: " + module)
        source = project.joinpath(*module.split(".")).with_suffix(".lean")
        if not source.is_file():
            raise FileNotFoundError("Missing Lean root module: " + str(source))
        visiting.add(module)
        for dep in local_imports(source):
            if project.joinpath(*dep.split(".")).with_suffix(".lean").is_file():
                visit(dep)
        visiting.remove(module)
        done.add(module)
        order.append(module)

    for module in roots:
        visit(module)
    return order


# Proof-search helper retained for development only. Certification never calls it.
REPAIR_MARKER = re.compile(
    r'(?m)^([ \t]+)-- NIGHTFALL_AUTOPROVE\n\1fail "NIGHTFALL_AUTOPROVE"$')
REPAIR_TACTICS = (
    "assumption", "rfl", "omega", "decide", "norm_num", "ring",
    "linarith", "positivity", "simp_all", "exact?", "aesop",
)


def repair_marked_proofs(text):
    def replace(match):
        indent = match.group(1)
        return indent + "first\n" + "\n".join(
            indent + "| " + tactic + " <;> done" for tactic in REPAIR_TACTICS)
    return REPAIR_MARKER.subn(replace, text)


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
        project = root / unit["directory"] / "project"
        modules = dependency_order(project, unit["modules"])
        (evidence / "module-order.json").write_text(json.dumps(modules, indent=2) + "\n")
        if "statement_types" in unit:
            sm = unit["statement_module"]
            if sm not in modules:
                raise ValueError("Main must import the frozen statement module")
            frozen = project.joinpath(*sm.split(".")).with_suffix(".lean").read_bytes()
            if hashlib.sha256(frozen).hexdigest() != unit["statement_sha256"]:
                raise ValueError("frozen statement source hash mismatch; obtain author review before changing it")
        source_hashes = {}
        for module in modules:
            rel = Path(*module.split("."))
            source = src / rel.with_suffix(".lean")
            target = obj / rel.with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            original = (project / rel.with_suffix(".lean")).read_bytes()
            if REPAIR_MARKER.search(original.decode("utf-8")):
                raise RuntimeError("Unfinished proof in " + module + "; complete and commit the Lean source before certification")
            source.write_bytes(original)
            source_hashes[module] = hashlib.sha256(original).hexdigest()
            (evidence / "source-sha256.json").write_text(json.dumps(source_hashes, indent=2) + "\n")
            run(module + "-compile", ["lean", "-o", str(target), str(source)])
            run(module + "-kernel", ["leanchecker", "-v", module])
        audit = src / "NightfallNamedAudit.lean"
        checks = "".join("example : " + proposition + " := @" + endpoint + "\n"
                         for endpoint, proposition in unit.get("statement_types", {}).items())
        audit.write_text("".join("import " + m + "\n" for m in unit["modules"]) + checks +
                         "".join("#print axioms " + n + "\n" for n in unit["declarations"]))
        log = run("named-axioms", ["lean", str(audit)])
        missing = [n for n in unit["declarations"] if not named_evidence(log, n)]
        if missing:
            raise RuntimeError("Missing or nonstandard axiom evidence: " + ", ".join(missing))
        if "statement_types" in unit:
            print("PASS: frozen statement audit " + statement_identity(unit), flush=True)
        print("PASS: source-only kernel replay and named axiom audit", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--unit", required=True, help="JSON unit object")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workspace", default="/tmp/mathlib4", type=Path)
    args = p.parse_args()
    replay(json.loads(args.unit), args.out.resolve(), args.workspace.resolve(), Path.cwd())
