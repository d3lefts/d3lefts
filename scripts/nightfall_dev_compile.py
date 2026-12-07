#!/usr/bin/env python3
"""Incremental development compile. Not a kernel receipt."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from nightfall_source_replay import local_imports, resolve_dependencies, repository_source_roots, verify_statement_sources
from nightfall_dev_cache import module_key, restore, store

def main():
    typed = len(sys.argv) > 1 and sys.argv[1] in ("--unit", "--selection-file")
    root = Path.cwd().resolve()
    unit = (json.loads(Path(sys.argv[2]).read_bytes())["unit"]
            if typed and sys.argv[1] == "--selection-file" else
            json.loads(sys.argv[2]) if typed else None)
    project = (root / unit["directory"] / "project").resolve() if typed else Path(sys.argv[1]).resolve()
    workspace = Path("/tmp/mathlib4") if typed else Path(sys.argv[2] if len(sys.argv) > 2 else "/tmp/mathlib4").resolve()
    pinned_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True).strip()
    external = [Path(p) for p in pinned_path.split(os.pathsep) if p]
    external = [p if p.is_absolute() else workspace / p for p in external]
    external.append(Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "lib/lean")
    cache = Path("/tmp/nightfall-dev-obj/v2")
    pin = None
    if typed:
        lock_bytes = (root / "docs/lean-compiler-lock.json").read_bytes()
        lock = json.loads(lock_bytes)
        version = subprocess.check_output(["lean", "--version"], text=True)
        mathlib = subprocess.check_output(["git", "-C", str(workspace), "rev-parse", "HEAD"], text=True).strip()
        if lock["lean_source_commit"] not in version or mathlib != lock["mathlib_commit"]:
            raise ValueError("compiler or Mathlib differs from pinned environment")
        pin = hashlib.sha256(lock_bytes + version.encode() + mathlib.encode()).hexdigest()
        modules, sources, _, edges = resolve_dependencies(project, unit["modules"], repository_source_roots(root), external)
        verify_statement_sources(unit, {m: sources[m].read_bytes() for m in modules}, edges)
    else:
        sources = {".".join(f.relative_to(project).with_suffix("").parts): f for f in sorted(project.rglob("*.lean"))}
        modules = list(sources)
        edges = {m: local_imports(f) for m, f in sources.items()}
    if not modules:
        raise ValueError("empty project")
    data = {m: sources[m].read_bytes() for m in modules}
    if typed and "statement_types" in unit:
        sm = unit["statement_module"]
        if sm not in data or hashlib.sha256(data[sm]).hexdigest() != unit["statement_sha256"]:
            raise ValueError("frozen statement source hash mismatch")
    deps = {m: [d for d in edges[m] if d in sources] for m in modules}
    with tempfile.TemporaryDirectory(prefix="nightfall-dev-") as tmp:
        src, obj = Path(tmp) / "src", Path(tmp) / "obj"
        src.mkdir()
        obj.mkdir()
        for m in modules:
            target = src.joinpath(*m.split(".")).with_suffix(".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data[m])
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *external]))
        env["LEAN_NUM_THREADS"] = "1"
        state, keys, hits, elapsed = {}, {}, set(), {}
        def build(m):
            out = obj.joinpath(*m.split(".")).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            key = module_key(pin, m, data[m], {d: keys[d] for d in deps[m]})
            if pin and restore(cache, key, out):
                return m, "ok", "(cached)", 0., key, True
            t = time.monotonic()
            try:
                p = subprocess.run(["lean", "-o", str(out), str(src.joinpath(*m.split(".")).with_suffix(".lean"))],
                                   cwd=src, env=env, text=True, capture_output=True, timeout=3000)
            except subprocess.TimeoutExpired:
                return m, "fail", "Lean compilation timed out", time.monotonic()-t, key, False
            status = "ok" if p.returncode == 0 else "fail"
            if status == "ok" and pin:
                store(cache, key, out)
            return m, status, p.stdout+p.stderr, time.monotonic()-t, key, False
        pending, running = set(modules), {}
        workers = 4
        with ThreadPoolExecutor(max_workers=workers) as pool:
            while pending or running:
                for m in sorted(pending):
                    if not all(d in state for d in deps[m]):
                        continue
                    if any(state[d] != "ok" for d in deps[m]):
                        state[m] = "skipped"
                        pending.remove(m)
                        continue
                    if len(running) < workers:
                        running[pool.submit(build, m)] = m
                        pending.remove(m)
                if not running:
                    if pending:
                        if any(all(d in state for d in deps[m]) for m in pending):
                            continue
                        raise RuntimeError("unresolved/cyclic imports: " + ", ".join(sorted(pending)))
                    break
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    running.pop(future)
                    m, st, log, dt, key, hit = future.result()
                    state[m], keys[m], elapsed[m] = st, key, dt
                    if hit:
                        hits.add(m)
                    print(f"##### {m}: {st} ({dt:.1f}s)", flush=True)
                    if log.strip():
                        print(log, flush=True)
        print("===== SUMMARY =====")
        for m in sorted(modules):
            print(f"{state.get(m)} {m}")
        print(f"diagnostic cache: {len(hits)}/{len(modules)} hits; compiled seconds sum {sum(elapsed.values()):.1f}")
        if len(state) != len(modules) or any(s != "ok" for s in state.values()):
            return 1
        if typed:
            # Cheap endpoint/type mismatch detection before launching a clean replay.
            audit = src / "NightfallDevEndpointAudit.lean"
            imports = "".join("import " + m + "\n" for m in unit["modules"])
            checks = "".join("example : " + proposition + " := @" + endpoint + "\n"
                             for endpoint, proposition in unit.get("statement_types", {}).items())
            if "statement_types" not in unit:
                checks = "".join("#check @" + n + "\n" for n in unit["declarations"])
            audit.write_text(imports + checks)
            p = subprocess.run(["lean", str(audit)], cwd=src, env=env, text=True, capture_output=True, timeout=3000)
            if p.returncode:
                print(p.stdout + p.stderr)
                return 1
            print("PASS: development endpoint check (not a kernel receipt)")
    return 0

if __name__ == "__main__":
    sys.exit(main())
