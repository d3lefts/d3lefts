#!/usr/bin/env python3
"""Development compile of a plain-module Lean source tree on the pinned GitHub runner.

Compiles every local module in dependency order (in parallel where possible),
continues past failures, and prints every diagnostic. Not a certification:
certification uses scripts/nightfall_source_replay.py (kernel replay + axiom audit).
"""
import os, subprocess, sys, time, json, tempfile, shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from nightfall_source_replay import local_imports, resolve_dependencies, repository_source_roots

if sys.argv[1] == "--unit":
    unit = json.loads(sys.argv[2])
    project = (Path(unit["directory"]) / "project").resolve()
    workspace = Path("/tmp/mathlib4")
    # Resolve imports against the exact pinned Mathlib/Lean object paths before
    # compiling local modules. The previous call omitted external paths, causing
    # every plain source project importing Mathlib to fail dependency preflight.
    pinned_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True
    ).strip()
    external = [Path(p) for p in pinned_path.split(os.pathsep) if p]
    external = [p if p.is_absolute() else workspace / p for p in external]
    external.append(Path(subprocess.check_output(
        ["lean", "--print-prefix"], text=True
    ).strip()) / "lib/lean")
    # Match the receipt runner's canonical-source import policy. Stage the
    # resolved files under their module paths so Lean sees one source root.
    roots, sources, _, _ = resolve_dependencies(
        project, unit["modules"], repository_source_roots(Path.cwd()), external
    )
    staged = tempfile.TemporaryDirectory(prefix="nightfall-dev-src-")
    project = Path(staged.name)
    for module in roots:
        target = project.joinpath(*module.split(".")).with_suffix(".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(sources[module], target)
else:
    project = Path(sys.argv[1]).resolve()
    roots = None
    workspace = Path(sys.argv[2] if len(sys.argv) > 2 else "/tmp/mathlib4")
obj = Path("/tmp/nightfall-dev-obj"); obj.mkdir(parents=True, exist_ok=True)
mods = {}
if not project.is_dir():
    raise ValueError("missing project")
for f in (sorted(project.rglob("*.lean")) if roots is None else
          [project.joinpath(*m.split(".")).with_suffix(".lean") for m in roots]):
    m = ".".join(f.relative_to(project).with_suffix("").parts)
    mods[m] = f
if not mods:
    raise ValueError("empty project")
deps = {m: [d for d in local_imports(f) if d in mods] for m, f in mods.items()}
env = os.environ.copy()
if roots is not None:
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *external]))
else:
    env["LEAN_PATH"] = str(obj) + os.pathsep + subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, text=True).strip()
state = {}
import hashlib
key = {}
def build(m):
    if any(state.get(d) != "ok" for d in deps[m]):
        state[m] = "skipped"; return m, "skipped", "", 0
    out = obj / Path(*m.split(".")).with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    key[m] = hashlib.sha256((mods[m].read_text() + "".join(key[d] for d in sorted(deps[m]))).encode()).hexdigest()
    stamp = out.with_suffix(".key")
    if out.exists() and stamp.exists() and stamp.read_text() == key[m]:
        state[m] = "ok"; return m, "ok", "(cached)", 0
    t = time.time()
    try:
        p = subprocess.run(["lean", "-o", str(out), str(mods[m])], cwd=project, env=env,
                       text=True, capture_output=True, timeout=3000)
    except subprocess.TimeoutExpired:
        state[m] = "fail"
        stamp.unlink(missing_ok=True)
        return m, "fail", "Lean compilation timed out", time.time() - t
    state[m] = "ok" if p.returncode == 0 else "fail"
    if state[m] == "ok":
        stamp.write_text(key[m])
    elif stamp.exists():
        stamp.unlink()
    return m, state[m], p.stdout + p.stderr, time.time() - t
pending = set(mods)
with ThreadPoolExecutor(max_workers=4) as ex:
    running = {}
    while pending or running:
        for m in sorted(pending):
            if all(d in state for d in deps[m]) and m not in running:
                running[m] = ex.submit(build, m)
        pending -= set(running)
        done = [m for m, f in running.items() if f.done()]
        for m in done:
            _, st, log, dt = running.pop(m).result()
            print(f"##### {m}: {st} ({dt:.0f}s)", flush=True)
            if log.strip():
                print(log, flush=True)
        # A dependency can finish after the scheduling scan but before the
        # completed-future scan. Recheck readiness before calling it a cycle.
        if pending and not running and not any(
            all(d in state for d in deps[m]) for m in pending
        ):
            raise RuntimeError("unresolved/cyclic imports: " + ", ".join(sorted(pending)))
        if not done:
            time.sleep(0.5)
print("===== SUMMARY =====")
for m in sorted(mods):
    print(f"{state.get(m)} {m}")
sys.exit(0 if len(state) == len(mods) and all(v == "ok" for v in state.values()) else 1)
