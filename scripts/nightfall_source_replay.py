#!/usr/bin/env python3
"""Compile a manuscript's plain Lean modules in one pinned GitHub runner.
No generated Lake projects, custom runners, or local compiler installation.
"""
import argparse
import base64
import hashlib
import heapq
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

from nightfall_e2e import named_evidence, validate, git, statement_identity
from nightfall_repair_contract import canonical_bytes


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


def require_committed_bytes(root, head, inputs):
    """Compare the bytes we will compile to regular blobs at the advertised SHA."""
    raw = subprocess.check_output(["git", "-C", str(root), "ls-tree", "-rz", head])
    tree = {}
    for row in raw.split(b"\0"):
        if row:
            meta, path = row.split(b"\t", 1)
            mode, kind, oid = meta.split()
            tree[path] = (mode, kind, oid.decode("ascii"))
    for path, data in sorted(inputs.items()):
        item = tree.get(path.encode("utf-8"))
        if not item or item[0] not in (b"100644", b"100755") or item[1] != b"blob":
            raise ValueError("source replay input is not a committed regular file: " + path)
        blob = b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        algo = "sha256" if len(item[2]) == 64 else "sha1"
        if hashlib.new(algo, blob).hexdigest() != item[2]:
            raise ValueError("source replay input differs from the committed bytes: " + path)


def verify_statement_sources(unit, sources, edges):
    """Freeze the definitions imported by the statement, not just its text."""
    if "statement_types" not in unit:
        return None
    module = unit["statement_module"]
    if module not in sources:
        raise ValueError("Main must import the frozen statement module")
    reachable = set()
    stack = [module]
    while stack:
        name = stack.pop()
        if name in reachable or name not in sources:
            continue
        reachable.add(name)
        stack.extend(edges[name])
    actual = {name: hashlib.sha256(sources[name]).hexdigest() for name in sorted(reachable)}
    if actual[module] != unit["statement_sha256"]:
        raise ValueError("frozen statement source hash mismatch; obtain author review before changing it")
    if "statement_sources" in unit and actual != unit["statement_sources"]:
        expected = unit["statement_sources"]
        changed = sorted(name for name in actual.keys() | expected.keys()
                         if actual.get(name) != expected.get(name))
        raise ValueError("frozen statement model imports changed: " + ", ".join(changed))
    return actual


def replay_workers():
    """Bound process concurrency by allocated CPUs; one Lean thread per process."""
    count = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
    # A conservative ceiling protects memory-heavy Lean jobs. CI may explicitly
    # lower this for heavy proofs, or raise it on a larger runner.
    configured = int(os.environ.get("NIGHTFALL_REPLAY_WORKERS", min(4, count)))
    if configured < 1:
        raise ValueError("NIGHTFALL_REPLAY_WORKERS must be positive")
    return min(configured, count)


def critical_path_ranks(modules, edges, costs=None):
    """Longest downstream weighted path, with deterministic cycle detection."""
    local = set(modules)
    deps = {m: set(edges[m]) & local for m in modules}
    children = {m: [] for m in modules}
    for m, ds in deps.items():
        for d in ds:
            children[d].append(m)
    ready = [m for m in modules if not children[m]]
    ranks = {}
    remaining = {m: len(children[m]) for m in modules}
    while ready:
        m = ready.pop()
        cost = (costs or {}).get(m, 1)
        ranks[m] = cost + max((ranks[c] for c in children[m]), default=0)
        for d in deps[m]:
            remaining[d] -= 1
            if remaining[d] == 0:
                ready.append(d)
    if len(ranks) != len(modules):
        raise ValueError("dependency cycle")
    return ranks


def schedule_modules(modules, edges, execute, workers):
    """Run each module exactly once, only after every local dependency passed.

    A failed compile OR kernel check blocks all its dependents. An unrelated
    worker already running may finish, but no final audit runs after a failure.
    """
    if workers < 1:
        raise ValueError("workers must be positive")
    if len(set(modules)) != len(modules):
        raise ValueError("duplicate module")
    local = set(modules)
    pending = {m: set(edges[m]) & local for m in modules}
    children = {m: [] for m in modules}
    for m, deps in pending.items():
        for d in deps:
            children[d].append(m)
    # Rank by longest downstream chain; prefer critical prerequisites over
    # equally ready but shorter branches. A cycle is rejected before execution.
    ranks = critical_path_ranks(modules, edges)
    ready = [(-ranks[m], m) for m in modules if not pending[m]]
    heapq.heapify(ready)
    active = {}
    results = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while ready or active:
            while ready and len(active) < workers:
                _, m = heapq.heappop(ready)
                active[pool.submit(execute, m)] = m
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            # Inspect all completed tasks for errors before unlocking children.
            completed = [(active.pop(f), f.result()) for f in done]
            for m, result in sorted(completed):
                results[m] = result
                for child in children[m]:
                    pending[child].remove(m)
                    if not pending[child]:
                        heapq.heappush(ready, (-ranks[child], child))
    if set(results) != local:
        raise ValueError("dependency scheduler did not close all modules (cycle)")
    return results


def module_fingerprints(modules, closure, lock_hash):
    """Merkle-style source identities, not standalone certification receipts.

    The lock identifies the trusted external environment. No object or receipt
    from another run is accepted by this function.
    """
    keys = {}
    for m in modules:
        entry = closure[m]
        deps = {d: keys[d] for d in entry["imports"] if d in closure}
        key = {"schema": "nightfall-module-source/v1", "module": m,
               "source_sha256": entry["sha256"], "compiler_lock_sha256": lock_hash,
               "imports": entry["imports"], "local_dependencies": deps}
        keys[m] = hashlib.sha256(canonical_bytes(key)).hexdigest()
    return keys


def file_sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def shard_plan(modules, edges, lanes=8):
    """Cut the DAG below joins and distribute ancestor-closed proof cones."""
    if lanes < 1:
        raise ValueError("lanes must be positive")
    local = set(modules)
    deps = {m: set(edges[m]) & local for m in modules}
    children = {m: set() for m in modules}
    for m, ds in deps.items():
        for d in ds:
            children[d].add(m)
    frontier = {m for m in modules if not children[m]}
    expanded = set()
    while frontier and len(frontier) < lanes * 4:
        candidates = [m for m in frontier if deps[m] and m not in expanded]
        if not candidates:
            break
        m = min(candidates, key=lambda x: (-len(deps[x]), x))
        frontier.remove(m)
        expanded.add(m)
        frontier.update(deps[m] - expanded)
    def ancestors(m):
        seen, stack = set(), [m]
        while stack:
            x = stack.pop()
            if x not in seen:
                seen.add(x)
                stack.extend(deps[x])
        return seen
    chunks = [set() for _ in range(lanes)]
    cones = [(m, ancestors(m)) for m in frontier]
    for m, cone in sorted(cones, key=lambda x: (-len(x[1]), x[0])):
        i = min(range(lanes), key=lambda i: (len(chunks[i] | cone), len(chunks[i]), i))
        chunks[i].update(cone)
    return [[m for m in modules if m in chunk] for chunk in chunks]


def object_identity(target):
    """Hash all object sidecars, not just the main olean."""
    paths = sorted(p for p in target.parent.glob(target.name + "*")
                   if p.is_file() and not p.is_symlink())
    return {p.name: file_sha256(p) for p in paths}


def restore_shard_object(target, module, key, dependencies, candidates):
    """Only same-run artifacts, checked against current source and actual imports.

    A manifest is not proof of provenance on its own. The calling workflow
    downloads only artifacts from its own trusted checkout/run. The caller
    must still independently kernel-check every restored module.
    """
    for base, records in candidates:
        record = records.get(module)
        if not record or record.get("source_key") != key or record.get("dependencies") != dependencies:
            continue
        files = record.get("files")
        if not isinstance(files, dict) or target.name not in files:
            raise ValueError("incomplete shard object: " + module)
        rel = Path(*module.split(".")).with_suffix(".olean")
        origin = base / "objects" / rel
        if object_identity(origin) != files:
            raise ValueError("corrupted shard object: " + module)
        for name in files:
            if Path(name).name != name or not name.startswith(target.name):
                raise ValueError("unsafe object filename")
            shutil.copyfile(origin.parent / name, target.parent / name)
        return True
    return False


REUSE_ENGINE_FILES = (
    ".github/workflows/nightfall-certify.yml",
    ".github/actions/setup-nightfall-lean/action.yml",
    "scripts/nightfall_source_replay.py",
    "scripts/nightfall_e2e.py",
    "scripts/nightfall_repair_contract.py",
    "scripts/nightfall_endpoint_plan.py",
    "scripts/check_nightfall_compiler_lock.py",
    "docs/lean-compiler-lock.json",
    "lean-toolchain",
)


def validate_prior_run(run, repo, run_id):
    """Never accept PR/fork, failed, or unrelated workflow artifacts."""
    branch = run.get("head_branch") or ""
    if (run.get("id") != run_id or run.get("status") != "completed"
            or run.get("conclusion") != "success"
            or run.get("event") not in ("push", "workflow_dispatch")
            or run.get("path") != ".github/workflows/nightfall-certify.yml"
            or (branch != "main" and not branch.startswith("cert/"))
            or (run.get("head_repository") or {}).get("full_name") != repo
            or not re.fullmatch(r"[0-9a-f]{40}", run.get("head_sha") or "")):
        raise ValueError("prior run is not an eligible successful source certification")
    return run["head_sha"]


def trusted_prior_objects(root, destination, run_id):
    """Recover an authenticated original-run artifact, not an arbitrary cache.

    Require identical compiler/runner/workflow bytes. The final runner still
    independently verifies all object dependencies, kernel terms and types.
    """
    repo = os.environ["GITHUB_REPOSITORY"]
    if run_id == int(os.environ["GITHUB_RUN_ID"]):
        raise ValueError("prior run must be distinct from this run")
    def api(path):
        return json.loads(subprocess.check_output(["gh", "api", path]))
    prefix = "/repos/" + repo
    run = api(prefix + "/actions/runs/" + str(run_id))
    commit = validate_prior_run(run, repo, run_id)
    for path in REUSE_ENGINE_FILES:
        old = api(prefix + "/contents/" + path + "?ref=" + commit)
        if old.get("encoding") != "base64" or base64.b64decode(old["content"]) != (root / path).read_bytes():
            raise ValueError("prior run used different certification engine or compiler lock: " + path)
    artifacts = api(prefix + "/actions/runs/" + str(run_id) + "/artifacts?name=nightfall-reusable-objects")["artifacts"]
    artifacts = [a for a in artifacts if a["name"] == "nightfall-reusable-objects" and not a["expired"]]
    if len(artifacts) != 1:
        raise ValueError("require exactly one unexpired reusable-object artifact")
    artifact = artifacts[0]
    provenance = artifact.get("workflow_run") or {}
    if (provenance.get("id") != run_id or provenance.get("head_sha") != commit
            or not re.fullmatch(r"sha256:[0-9a-f]{64}", artifact.get("digest") or "")):
        raise ValueError("artifact provenance or digest missing")
    destination.mkdir()
    archive = destination / "archive.zip"
    with archive.open("wb") as out:
        subprocess.run(["gh", "api", prefix + "/actions/artifacts/" + str(artifact["id"]) + "/zip"],
                       stdout=out, check=True)
    if file_sha256(archive) != artifact["digest"][7:]:
        raise ValueError("prior artifact digest mismatch")
    with zipfile.ZipFile(archive) as z:
        for member in z.infolist():
            name = Path(member.filename)
            if name.is_absolute() or ".." in name.parts or (member.external_attr >> 16) & 0o170000 == 0o120000:
                raise ValueError("unsafe artifact entry")
            if name.as_posix() != "objects.json" and (not name.parts or name.parts[0] != "objects"):
                raise ValueError("unexpected artifact entry")
            if member.is_dir():
                continue
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with z.open(member) as src, target.open("xb") as out:
                shutil.copyfileobj(src, out)
    archive.unlink()
    manifest = json.loads((destination / "objects.json").read_bytes())
    if manifest.get("run_id") != str(run_id) or manifest.get("commit") != commit:
        raise ValueError("prior object manifest provenance mismatch")
    if not isinstance(manifest.get("records"), dict) or any(
            row.get("status") not in ("fresh-compile-and-kernel-pass", "same-run-object-fresh-kernel-pass",
                                      "prior-object-fresh-kernel-pass") for row in manifest["records"].values()):
        raise ValueError("missing or unchecked prior object records")
    return manifest["records"], {"run_id": run_id, "commit": commit,
                                 "artifact_id": artifact["id"], "artifact_digest": artifact["digest"]}


def prior_rebuild_modules(unit, statement_sources, prior_commit, current_commit):
    """Across commits, re-elaborate the actual current statement model.

    Reused terms certify the resulting exact theorem types, not a fresh
    elaboration of the unchanged proof source. Named-only receipts cannot
    cross this boundary. Dynamic elaboration inputs are not inferred from
    source hashes alone.
    """
    if prior_commit == current_commit:
        return set()
    if "statement_sources" not in unit or not statement_sources or statement_sources != unit["statement_sources"]:
        raise ValueError("cross-commit proof-object reuse requires a frozen typed statement model")
    return set(statement_sources)


def replay(unit, evidence, workspace, root, selection=None, shard=None, shard_dir=None, lanes=8,
           reuse_run=None, export_dir=None):
    validate({"schema": "nightfall-e2e/v1", "manuscript": "source replay", "units": [unit]})
    if "modules" not in unit:
        raise ValueError("source-only runner requires modules")
    if selection is not None and evidence.exists() and any(evidence.iterdir()):
        raise ValueError("canonical replay requires a fresh evidence directory")
    evidence.mkdir(parents=True, exist_ok=True)
    lock_path = "docs/lean-compiler-lock.json"
    lock_bytes = (root / lock_path).read_bytes()
    lock = json.loads(lock_bytes)
    head = git("rev-parse", "HEAD")
    context = selection["context"] if selection is not None else None
    if context is not None and (context["scope"] not in ("named endpoints", "focused", "full typed inventory")
                                or selection["mode"] != "receipt" or selection["unit"] != unit):
        raise ValueError("invalid canonical receipt selection")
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
                    print(line if label == "named-axioms" else "[" + label + "] " + line, end="", flush=True)
                    log.write(line)
                if p.wait():
                    raise RuntimeError(label + " failed; see exact compiler diagnostic")
            return (evidence / (label + ".log")).read_text()
        project = root / unit["directory"] / "project"
        modules, sources, objects, edges = resolve_dependencies(
            project, unit["modules"], repository_source_roots(root), external)
        source_bytes = {m: sources[m].read_bytes() for m in modules}
        closure = {}
        committed_inputs = {lock_path: lock_bytes}
        for m in modules:
            # All source inputs must resolve inside this exact repository checkout.
            location = sources[m].relative_to(root.resolve()).as_posix()
            data = source_bytes[m]
            committed_inputs[location] = data
            if REPAIR_MARKER.search(data.decode("utf-8")):
                raise RuntimeError("Unfinished proof in " + m + "; complete and commit the Lean source before certification")
            closure[m] = {"path": location, "sha256": hashlib.sha256(data).hexdigest(),
                          "imports": edges[m]}
        if context is not None:
            manifest = (root / context["manifest_path"]).read_bytes()
            if hashlib.sha256(manifest).hexdigest() != context["manifest_sha256"]:
                raise ValueError("receipt manifest differs from the selected bytes")
            committed_inputs[context["manifest_path"]] = manifest
            require_committed_bytes(root, head, committed_inputs)
            (evidence / "selection.json").write_bytes(canonical_bytes(selection))
        (evidence / "dependency-closure.json").write_text(json.dumps({
            "modules": closure, "pinned_external_objects": {m: str(p) for m, p in objects.items()}
        }, indent=2) + "\n")
        (evidence / "source-sha256.json").write_text(json.dumps(
            {m: closure[m]["sha256"] for m in modules}, indent=2) + "\n")
        print("PASS: import preflight; " + str(len(modules)) + " source modules, " +
              str(len(objects)) + " pinned external imports", flush=True)
        (evidence / "module-order.json").write_text(json.dumps(modules, indent=2) + "\n")
        statement_sources = verify_statement_sources(unit, source_bytes, edges)
        if statement_sources is not None:
            (evidence / "statement-sources.json").write_bytes(canonical_bytes(statement_sources) + b"\n")
        if (shard is not None or shard_dir is not None or reuse_run is not None or export_dir is not None) and context is None:
            raise ValueError("distributed replay requires a canonical selection")
        if sum(x is not None for x in (shard, shard_dir, reuse_run)) > 1:
            raise ValueError("cannot mix shard production, same-run assembly and prior-run reuse")
        selection_hash = hashlib.sha256(canonical_bytes(selection)).hexdigest() if selection else None
        run_id = os.environ.get("GITHUB_RUN_ID")
        if (shard is not None or shard_dir is not None or reuse_run is not None or export_dir is not None) and not run_id:
            raise ValueError("distributed replay requires a GitHub run identity")
        plan = shard_plan(modules, edges, lanes) if shard is not None or shard_dir is not None else None
        candidates = []
        prior_provenance = None
        rebuild_model = set()
        if reuse_run is not None:
            base = tmp / "prior-objects"
            records, prior_provenance = trusted_prior_objects(root, base, reuse_run)
            rebuild_model = prior_rebuild_modules(unit, statement_sources, prior_provenance["commit"], head)
            prior_provenance["fresh_statement_model_modules"] = sorted(rebuild_model)
            candidates.append((base, records))
            (evidence / "prior-object-provenance.json").write_bytes(canonical_bytes(prior_provenance) + b"\n")
        if shard_dir is not None:
            for i, planned in enumerate(plan):
                base = shard_dir / ("nightfall-proof-shard-" + str(i))
                manifest = json.loads((base / "shard.json").read_bytes())
                expected = {"run_id": run_id, "commit": head, "selection_sha256": selection_hash,
                            "lane": i, "lanes": lanes}
                if any(manifest.get(k) != v for k, v in expected.items()):
                    raise ValueError("shard provenance mismatch: " + str(i))
                if any(row.get("status") != "source-compiled-for-final-kernel" for row in manifest["records"].values()):
                    raise ValueError("unexpected shard evidence state: " + str(i))
                if set(manifest["records"]) != set(planned):
                    raise ValueError("shard coverage mismatch: " + str(i))
                candidates.append((base, manifest["records"]))
        if shard is not None and not 0 <= shard < lanes:
            raise ValueError("invalid shard index")
        selected_modules = plan[shard] if shard is not None else modules
        workers = replay_workers()
        keys = module_fingerprints(modules, closure, hashlib.sha256(lock_bytes).hexdigest())
        checkpoints = evidence / "module-checkpoints"
        checkpoints.mkdir(exist_ok=False)
        (evidence / "module-source-keys.json").write_bytes(canonical_bytes(keys) + b"\n")
        print(f"START: {len(modules)} source modules; {workers} dependency-aware workers", flush=True)
        replay_started = time.monotonic()

        identities = {}
        def execute(module):
            started = time.monotonic()
            rel = Path(*module.split("."))
            source = src / rel.with_suffix(".lean")
            target = obj / rel.with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            target.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(source_bytes[module])
            dependencies = {d: identities[d] for d in edges[module] if d in keys}
            restored = module not in rebuild_model and restore_shard_object(target, module, keys[module], dependencies, candidates)
            if not restored:
                run(module + "-compile", ["lean", "-o", str(target), str(source)])
            else:
                (evidence / (module + "-compile.log")).write_text("Verified source-built object transport; fresh kernel check follows.\n")
            compiled = time.monotonic()
            if shard is None:
                run(module + "-kernel", ["leanchecker", "-v", module])
            else:
                (evidence / (module + "-kernel.log")).write_text("Independent kernel check deferred to final assembly; not a receipt.\n")
            finished = time.monotonic()
            files = object_identity(target)
            if target.name not in files:
                raise ValueError("missing module object: " + module)
            identities[module] = hashlib.sha256(canonical_bytes(files)).hexdigest()
            record = {
                "schema": "nightfall-module-evidence/v1",
                "module": module, "source_key": keys[module],
                "object_sha256": file_sha256(target),
                "compile_log_sha256": file_sha256(evidence / (module + "-compile.log")),
                "kernel_log_sha256": file_sha256(evidence / (module + "-kernel.log")),
                "compile_seconds": round(compiled - started, 3),
                "kernel_seconds": round(finished - compiled, 3),
                "status": ("source-compiled-for-final-kernel" if shard is not None else
                           ("prior-object-fresh-kernel-pass" if reuse_run is not None else "same-run-object-fresh-kernel-pass") if restored else
                           "fresh-compile-and-kernel-pass"),
                "files": files, "dependencies": dependencies,
            }
            path = checkpoints / (module + ".json")
            temp = path.with_suffix(".tmp")
            temp.write_bytes(canonical_bytes(record) + b"\n")
            temp.replace(path)
            print(f"PASS: module {module}; {finished-started:.2f}s", flush=True)
            return record

        completed = schedule_modules(selected_modules, edges, execute, workers)
        if shard is not None:
            shutil.move(str(obj), str(evidence / "objects"))
            manifest = {"run_id": run_id, "commit": head, "selection_sha256": selection_hash,
                        "lane": shard, "lanes": lanes, "records": completed}
            (evidence / "shard.json").write_bytes(canonical_bytes(manifest) + b"\n")
            print("PASS: source-built shard; independent kernel checks pending (not a manuscript receipt)", flush=True)
            return
        metrics = {"workers": workers, "module_count": len(completed),
                   "wall_seconds": round(time.monotonic() - replay_started, 3),
                   "compile_seconds_sum": sum(x["compile_seconds"] for x in completed.values()),
                   "kernel_seconds_sum": sum(x["kernel_seconds"] for x in completed.values()),
                   "mode": ("verified-prior-object-kernel-replay" if reuse_run is not None else
                            "distributed-source-rebuild" if shard_dir is not None else "cold-source-rebuild"),
                   "reused_objects": sum(x["status"] != "fresh-compile-and-kernel-pass" for x in completed.values())}
        (evidence / "replay-metrics.json").write_bytes(canonical_bytes(metrics) + b"\n")
        print("PASS: all source module compile and kernel checks", flush=True)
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
        if export_dir is not None:
            export_dir.mkdir(parents=True, exist_ok=False)
            shutil.move(str(obj), str(export_dir / "objects"))
            manifest = {"run_id": run_id, "commit": head, "selection_sha256": selection_hash,
                        "records": completed, "replay_mode": metrics["mode"],
                        "prior_provenance": prior_provenance}
            (export_dir / "objects.json").write_bytes(canonical_bytes(manifest) + b"\n")
        if context is not None:
            # Only reached after successful kernel checking and the named audit.
            # This is not an independent semantic sign-off on the PDF.
            receipt = {
                "schema": "nightfall-kernel-receipt/v2",
                "commit": head,
                "scope": context["scope"],
                "selection_sha256": hashlib.sha256(canonical_bytes(selection)).hexdigest(),
                "compiler_lock_sha256": hashlib.sha256(lock_bytes).hexdigest(),
                "mathlib_commit": lock["mathlib_commit"],
                "lean_source_commit": lock["lean_source_commit"],
                "source_closure_sha256": hashlib.sha256(canonical_bytes(closure)).hexdigest(),
                "declarations": sorted(unit["declarations"]),
                "statement_identity": statement_identity(unit) if "statement_types" in unit else None,
                "statement_sources": statement_sources,
                "statement_model_locked": "statement_sources" in unit,
                "manuscript_boundary": context.get("manuscript_boundary"),
                "obligations": context.get("obligations"),
                "manuscript_semantic_signoff": False,
                "replay_mode": metrics["mode"],
                "same_run_objects": metrics["reused_objects"] if shard_dir is not None else 0,
                "prior_run_objects": metrics["reused_objects"] if reuse_run is not None else 0,
                "prior_object_provenance": prior_provenance,
            }
            (evidence / "receipt.json").write_bytes(canonical_bytes(receipt) + b"\n")
        print("PASS: source-only kernel replay and named axiom audit", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--unit", help="Legacy or standalone JSON unit object")
    group.add_argument("--selection-file", type=Path, help="Canonical checkout-bound selection")
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--workspace", default="/tmp/mathlib4", type=Path)
    transport = p.add_mutually_exclusive_group()
    transport.add_argument("--shard", type=int)
    transport.add_argument("--shard-dir", type=Path)
    transport.add_argument("--reuse-run", type=int)
    p.add_argument("--export-objects", type=Path)
    p.add_argument("--lanes", type=int, default=8)
    args = p.parse_args()
    selection = json.loads(args.selection_file.read_bytes()) if args.selection_file else None
    unit = selection["unit"] if selection else json.loads(args.unit)
    replay(unit, args.out.resolve(), args.workspace.resolve(), Path.cwd(), selection, args.shard, args.shard_dir, args.lanes, args.reuse_run, args.export_objects)
