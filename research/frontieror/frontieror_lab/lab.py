"""Local utilities. No network requests, tokens or submission API."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
import zipfile
from decimal import Decimal

SLUG = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*\Z")
MAX_ZIP = 4_000_000  # conservative interpretation of 4 MB
MAX_OUTPUT = 16_000_000
MAX_ENTRIES = 10_000
MAX_UNPACKED = 256_000_000

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read_json(path):
    def invalid(value):
        raise ValueError(f"nonfinite JSON number: {value}")
    return json.loads(Path(path).read_text(), parse_float=Decimal, parse_constant=invalid)

def dump(path, record):
    Path(path).write_text(json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + "\n")

def valid_slug(slug):
    if not isinstance(slug, str) or not SLUG.fullmatch(slug):
        raise ValueError("invalid problem slug")
    return slug

def initialize(root):
    root = Path(root)
    for name in ("data", "algorithms", "checkers", "runs", "exports", "logs", "graphs", "starter"):
        (root / name).mkdir(parents=True, exist_ok=True)
    return root

def snapshot(folder):
    folder = Path(folder)
    result = {}
    for file in sorted(folder.rglob("*")):
        if file.is_symlink():
            raise ValueError(f"symlink forbidden: {file}")
        if file.is_file():
            result[file.relative_to(folder).as_posix()] = sha(file)
    return result

def execute(argv, cwd, timeout, log):
    # POSIX-only local smoke runner; not a security sandbox. Explicit opt-in.
    start = time.monotonic()
    env = {"PATH": os.environ.get("PATH", ""), "HOME": str(cwd),
           "OMP_NUM_THREADS": "2", "OPENBLAS_NUM_THREADS": "2",
           "MKL_NUM_THREADS": "2", "PYTHONUNBUFFERED": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    with Path(log).open("wb") as stream:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = proc.wait(timeout=timeout)
            return ("ok" if code == 0 else "crash", code, time.monotonic() - start)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            return ("timeout", proc.returncode, time.monotonic() - start)
        finally:
            # Also terminate any remaining children in the created process group.
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

def run_case(*, slug, algorithm, instance, checker, seconds, receipt_dir, trusted=False):
    """Local trusted-code diagnostic. Checker is a separate CLI adapter.

    Adapter receives --instance/--solution/--output and writes:
    {"accepted": true|false, "objective_value": numeric, "reason": string}.
    Its accepted verdict is an adapter assertion, not independent review.
    """
    if not trusted:
        raise ValueError("local execution requires explicit --trusted-local; use official Docker for generated code")
    valid_slug(slug)
    if seconds not in (10, 60, 300):
        raise ValueError("unsupported time class")
    algorithm, instance, checker = map(lambda p: Path(p).resolve(), (algorithm, instance, checker))
    if algorithm == checker.parent or algorithm in checker.parents:
        raise ValueError("checker must live outside algorithm folder")
    receipt_dir = Path(receipt_dir).resolve()
    if receipt_dir == algorithm or algorithm in receipt_dir.parents:
        raise ValueError("receipt directory must be outside solver")
    receipt_dir.mkdir(parents=True, exist_ok=False)
    if not (algorithm / "solve.py").is_file():
        raise ValueError("missing solve.py")
    inputs = {"instance_sha256": sha(instance), "checker_sha256": sha(checker),
              "algorithm_files": snapshot(algorithm)}
    out = receipt_dir / "solution.json"
    check = receipt_dir / "check.json"
    args = [sys.executable, str(algorithm / "solve.py"), "--problem", slug,
            "--instance", str(instance), "--output", str(out), "--time-limit", str(seconds)]
    status, code, elapsed = execute(args, algorithm, seconds, receipt_dir / "solver.log")
    receipt = {"schema_version": 1, "slug": slug, "inputs": inputs, "solver_argv": args,
               "python": sys.version, "seconds": seconds, "elapsed_seconds": elapsed,
               "solver_exit": code, "status": status, "accepted": False,
               "scope": "trusted local diagnostic only; not official sandbox/scoring or independent review"}
    try:
        if status == "ok":
            if not out.is_file() or out.is_symlink() or out.stat().st_size > MAX_OUTPUT:
                raise ValueError("missing/oversized solution")
            obj = read_json(out)
            if not isinstance(obj, dict) or type(obj.get("objective_value")) not in (int, Decimal):
                raise ValueError("missing numeric objective_value")
            receipt["solution_sha256"] = sha(out)
            argv = [sys.executable, str(checker), "--instance", str(instance),
                    "--solution", str(out), "--output", str(check)]
            receipt["checker_argv"] = argv
            checker_status, checker_exit, _ = execute(argv, checker.parent, 60, receipt_dir / "checker.log")
            receipt["checker_exit"] = checker_exit
            if checker_status != "ok" or not check.is_file() or check.is_symlink():
                raise ValueError("checker failed")
            verdict = read_json(check)
            if not isinstance(verdict, dict) or type(verdict.get("accepted")) is not bool:
                raise ValueError("invalid checker verdict")
            if verdict["accepted"] and type(verdict.get("objective_value")) not in (int, Decimal):
                raise ValueError("accepted verdict missing numeric recomputed objective")
            receipt.update(status="accepted_local" if verdict["accepted"] else "rejected",
                           accepted=verdict["accepted"], checker_result_sha256=sha(check),
                           recomputed_objective=str(verdict.get("objective_value")),
                           reason=str(verdict.get("reason", "")))
            if sha(out) != receipt["solution_sha256"]:
                raise ValueError("checker changed solution")
        if (inputs["instance_sha256"] != sha(instance) or inputs["checker_sha256"] != sha(checker)
                or inputs["algorithm_files"] != snapshot(algorithm)):
            raise ValueError("input mutation detected")
    except (ValueError, OSError, TypeError) as exc:
        receipt.update(status="invalid", accepted=False, reason=str(exc))
    dump(receipt_dir / "receipt.json", receipt)
    return receipt

def bundle(*, algorithm_root, manifest, output):
    """Write a deterministic, explicitly allowlisted local ZIP, never upload it."""
    root, output = Path(algorithm_root).resolve(), Path(output).resolve()
    if output.exists() or output.is_relative_to(root):
        raise ValueError("output must be new and outside algorithm root")
    if not isinstance(manifest, dict) or not manifest:
        raise ValueError("manifest must map every intended open-round slug to its file list")
    entries = []
    for slug, names in sorted(manifest.items()):
        valid_slug(slug)
        if (not isinstance(names, list) or not all(isinstance(n, str) for n in names)
                or len(names) != len(set(names)) or "solve.py" not in names):
            raise ValueError(f"invalid file list for {slug}")
        folder = root / slug
        if folder.is_symlink() or not folder.is_dir():
            raise ValueError(f"invalid solver folder {slug}")
        for name in sorted(names):
            parts = name.split("/")
            if ("\\" in name or any(not p or p.startswith(".") for p in parts)
                or any(p in ("__pycache__", "__MACOSX") for p in parts)
                or not all(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", p) for p in parts)):
                raise ValueError(f"unsafe archive path: {name}")
            file = folder / name
            if any(p.is_symlink() for p in [file, *file.parents] if p.is_relative_to(root)):
                raise ValueError(f"symlink: {file}")
            if not file.is_file() or file.stat().st_nlink != 1 or file.suffix not in {".py", ".json", ".txt", ".csv", ".toml"}:
                raise ValueError(f"unsupported archive member: {name}")
            entries.append((f"{slug}/{name}", file))
    if len(entries) > MAX_ENTRIES or sum(f.stat().st_size for _, f in entries) > MAX_UNPACKED:
        raise ValueError("unpacked limits exceeded")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        target = Path(tmp) / "bundle.zip"
        hashes = {}
        with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for name, file in entries:
                content = file.read_bytes()
                info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                archive.writestr(info, content)
                hashes[name] = hashlib.sha256(content).hexdigest()
        if target.stat().st_size > MAX_ZIP:
            raise ValueError("archive too large")
        # Exclusive create; never replace an earlier submission artifact.
        with output.open("xb") as dest:
            dest.write(target.read_bytes())
    return {"schema_version": 1, "archive_sha256": sha(output), "bytes": output.stat().st_size,
            "members": hashes, "status": "packaged_only_not_submitted",
            "scope": "explicit file allowlist; no checker, eligibility or secret-content assurance"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    init = sub.add_parser("init")
    init.add_argument("--root", default=".local")
    run = sub.add_parser("run")
    for name in ("slug", "algorithm", "instance", "checker", "receipt-dir"):
        run.add_argument("--" + name, required=True)
    run.add_argument("--seconds", type=int, default=60)
    run.add_argument("--trusted-local", action="store_true")
    pack = sub.add_parser("bundle")
    for name in ("algorithm-root", "manifest", "output"):
        pack.add_argument("--" + name, required=True)
    args = vars(parser.parse_args())
    command = args.pop("command")
    if command == "init":
        print(initialize(args["root"]))
    elif command == "run":
        args["trusted"] = args.pop("trusted_local")
        receipt = run_case(**args)
        print(json.dumps(receipt, indent=2))
        return int(not receipt["accepted"])
    else:
        args["manifest"] = read_json(args["manifest"])
        print(json.dumps(bundle(**args), indent=2))
    return 0

if __name__ == "__main__":
    sys.exit(main())
