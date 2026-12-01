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
        for name in match.group(1).split():
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z][A-Za-z0-9_']*)*", name):
                raise ValueError("Unsupported Lean import syntax in " + str(source) + ": " + name)
            names.append(name)
    return names


def repository_source_roots(root):
    """Only established canonical roots; never search arbitrary research drafts."""
    formal = root / "research/nightfall/formalization"
    vendor = formal / "vendor"
    # Each immediate formalization directory is a canonical Lean source root.
    # Vendored packages are one level deeper. Never scan unrelated drafts.
    if not formal.is_dir():
        return []
    first_party = sorted(p for p in formal.iterdir()
                         if p.is_dir() and p.name != "vendor" and not p.name.startswith("."))
    packages = sorted(p for p in vendor.iterdir()
                      if p.is_dir() and not p.name.startswith(".")) if vendor.is_dir() else []
    return first_party + packages


def resolve_dependencies(project, roots, fallback=(), external=()):
    """Resolve all reachable imports before invoking Lean.

    The manuscript's explicit project is authoritative. Missing imports may use
    the canonical repository and vendored roots, but conflicting fallback files
    are rejected. External modules must actually exist in the pinned object
    search path. The explicit entry modules must be in the manuscript project.
    """
    project = project.resolve()
    fallback = list(dict.fromkeys(p.resolve() for p in fallback
                                  if p.resolve() != project))
    external = list(dict.fromkeys(p.resolve() for p in external))
    order, sources, objects, edges = [], {}, {}, {}
    visiting = []

    def candidates(base_paths, rel):
        return list(dict.fromkeys((p / rel).resolve() for p in base_paths
                                   if (p / rel).is_file()))

    def visit(module, is_root=False):
        if module in visiting:
            raise ValueError("Cyclic local Lean imports: " + " -> ".join(visiting + [module]))
        if module in sources or module in objects:
            if is_root and not project.joinpath(*module.split(".")).with_suffix(".lean").is_file():
                raise FileNotFoundError("Missing Lean root module: " + module)
            return
        rel = Path(*module.split(".")).with_suffix(".lean")
        primary = project / rel
        if primary.is_file():
            source = primary.resolve()
        elif is_root:
            raise FileNotFoundError("Missing Lean root module: " + str(primary))
        else:
            choices = candidates(fallback, rel)
            if len(choices) > 1:
                raise ValueError("Ambiguous Lean import " + module + " via " +
                                 " -> ".join(visiting) + ": " + ", ".join(map(str, choices)))
            if not choices:
                objs = candidates(external, rel.with_suffix(".olean"))
                if not objs:
                    raise FileNotFoundError("Unresolved Lean import: " + " -> ".join(visiting + [module]))
                if len(objs) > 1:
                    raise ValueError("Ambiguous external Lean import " + module + ": " +
                                     ", ".join(map(str, objs)))
                objects[module] = objs[0]
                return
            source = choices[0]
        if candidates(external, rel.with_suffix(".olean")):
            raise ValueError("Repository Lean module shadows pinned external module: " + module)
        visiting.append(module)
        deps = local_imports(source)
        edges[module] = deps
        for dep in deps:
            visit(dep)
        visiting.pop()
        sources[module] = source
        order.append(module)

    for module in roots:
        visit(module, is_root=True)
    return order, sources, objects, edges


def dependency_order(project, roots, fallback=(), external=()):
    return resolve_dependencies(project, roots, fallback, external)[0]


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
        pinned_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True).strip()
        external = [Path(p) for p in pinned_path.split(os.pathsep) if p]
        external = [p if p.is_absolute() else workspace / p for p in external]
        external.append(Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean")
        env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *external]))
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
        modules, sources, objects, edges = resolve_dependencies(
            project, unit["modules"], repository_source_roots(root), external)
        source_bytes = {m: sources[m].read_bytes() for m in modules}
        closure = {}
        for m in modules:
            # All source inputs must resolve inside this exact repository checkout.
            location = sources[m].relative_to(root.resolve()).as_posix()
            data = source_bytes[m]
            if REPAIR_MARKER.search(data.decode("utf-8")):
                raise RuntimeError("Unfinished proof in " + m + "; complete and commit the Lean source before certification")
            closure[m] = {"path": location, "sha256": hashlib.sha256(data).hexdigest(),
                          "imports": edges[m]}
        (evidence / "dependency-closure.json").write_text(json.dumps({
            "modules": closure, "pinned_external_objects": {m: str(p) for m, p in objects.items()}
        }, indent=2) + "\n")
        (evidence / "source-sha256.json").write_text(json.dumps(
            {m: closure[m]["sha256"] for m in modules}, indent=2) + "\n")
        print("PASS: import preflight; " + str(len(modules)) + " source modules, " +
              str(len(objects)) + " pinned external imports", flush=True)
        (evidence / "module-order.json").write_text(json.dumps(modules, indent=2) + "\n")
        if "statement_types" in unit:
            sm = unit["statement_module"]
            if sm not in modules:
                raise ValueError("Main must import the frozen statement module")
            frozen = source_bytes[sm]
            if hashlib.sha256(frozen).hexdigest() != unit["statement_sha256"]:
                raise ValueError("frozen statement source hash mismatch; obtain author review before changing it")
        for module in modules:
            rel = Path(*module.split("."))
            source = src / rel.with_suffix(".lean")
            target = obj / rel.with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(source_bytes[module])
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
