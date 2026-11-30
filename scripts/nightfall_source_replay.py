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

from nightfall_e2e import named_evidence, validate, git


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


# Rewrite only an explicitly marked proof body; leave the statement unchanged.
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


def digest(data):
    return hashlib.sha256(data).hexdigest()


def module_key(module, source, dependencies, build_identity):
    """Commit to exact source bytes and all transitive local build inputs."""
    identity = [build_identity, module, digest(source), sorted(dependencies.items())]
    return digest(json.dumps(identity, separators=(",", ":")).encode())


def module_files(target):
    return sorted(p for p in target.parent.glob(target.name + "*")
                  if p.is_file() and not p.is_symlink())


def restore_module(cache, key, target):
    if cache is None:
        return False
    entry = cache / key
    try:
        manifest = json.loads((entry / "manifest.json").read_text())
        if not isinstance(manifest, dict) or target.name not in manifest:
            return False
        payload = {}
        for name, expected in manifest.items():
            if Path(name).name != name or not name.startswith(target.name):
                return False
            source = entry / name
            if source.is_symlink() or not source.is_file():
                return False
            data = source.read_bytes()
            if digest(data) != expected:
                return False
            payload[name] = data
        for name, data in payload.items():
            (target.parent / name).write_bytes(data)
        return True
    except (OSError, ValueError, TypeError):
        return False


def checkpoint_module(cache, key, target):
    if cache is None:
        return
    entry = cache / key
    entry.mkdir(parents=True, exist_ok=True)
    manifest = {}
    for path in module_files(target):
        data = path.read_bytes()
        (entry / path.name).write_bytes(data)
        manifest[path.name] = digest(data)
    if target.name not in manifest:
        raise RuntimeError("Missing compiled module: " + str(target))
    tmp = entry / "manifest.pending"
    tmp.write_text(json.dumps(manifest, sort_keys=True))
    tmp.replace(entry / "manifest.json")


def replay(unit, evidence, workspace, root, module_cache=None):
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
    # This opt-in cache speeds up development; it is deliberately disabled
    # for the independent clean manuscript replay.
    build_identity = [
        "nightfall-dev-cache-v1", digest((root / "docs/lean-compiler-lock.json").read_bytes()),
        digest(Path(__file__).read_bytes()), version, os.uname().sysname, os.uname().machine,
    ]
    if module_cache is not None:
        module_cache.mkdir(parents=True, exist_ok=True)
    # Keep our proof objects outside the cached Mathlib tree.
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
        keys = {}
        reused, checked = [], []
        for module in modules:
            rel = Path(*module.split("."))
            source = src / rel.with_suffix(".lean")
            target = obj / rel.with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            original = project / rel.with_suffix(".lean")
            data = original.read_bytes()
            candidate, repairs = repair_marked_proofs(data.decode("utf-8"))
            if repairs and module_cache is not None:
                raise RuntimeError("Commit proof source before using the development cache: " +
                                   module)
            source.write_bytes(candidate.encode("utf-8"))
            if repairs:
                snapshot = evidence / "generated-source" / rel.with_suffix(".lean")
                snapshot.parent.mkdir(parents=True, exist_ok=True)
                snapshot.write_bytes(source.read_bytes())
                print("Proof search: " + module + " (" + str(repairs) + " goals); SHA256 " +
                      hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
            deps = {name: keys[name] for name in local_imports(original) if name in keys}
            key = keys[module] = module_key(module, data, deps, build_identity)
            # Always freshly elaborate and kernel-replay the requested roots.
            # Dependencies are eligible only after a prior successful kernel check.
            cache = module_cache if module not in unit["modules"] else None
            if restore_module(cache, key, target):
                reused.append(module)
                print("=== " + module + " restored kernel-checked checkpoint " + key + " ===",
                      flush=True)
            else:
                run(module + "-compile", ["lean", "-o", str(target), str(source)])
                run(module + "-kernel", ["leanchecker", "-v", module])
                checkpoint_module(cache, key, target)
                checked.append(module)
            (evidence / "dev-module-replay.json").write_text(json.dumps(
                {"development_cache_enabled": module_cache is not None, "reused": reused,
                 "freshly_kernel_checked": checked}, indent=2) + "\n")
        audit = src / "NightfallNamedAudit.lean"
        audit.write_text("".join("import " + m + "\n" for m in unit["modules"]) +
                         "".join("#print axioms " + n + "\n" for n in unit["declarations"]))
        log = run("named-axioms", ["lean", str(audit)])
        missing = [n for n in unit["declarations"] if not named_evidence(log, n)]
        if missing:
            raise RuntimeError("Missing or nonstandard axiom evidence: " + ", ".join(missing))
        if module_cache is None:
            print("PASS: source-only kernel replay and named axiom audit", flush=True)
        else:
            print("PASS: incremental development replay and named axiom audit (not a clean receipt)",
                  flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--unit", required=True, help="JSON unit object")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workspace", default="/tmp/mathlib4", type=Path)
    p.add_argument("--dev-module-cache", type=Path,
                   help="Opt-in incremental cache for development, never for clean certification")
    args = p.parse_args()
    replay(json.loads(args.unit), args.out.resolve(), args.workspace.resolve(), Path.cwd(),
           args.dev_module_cache.resolve() if args.dev_module_cache else None)

