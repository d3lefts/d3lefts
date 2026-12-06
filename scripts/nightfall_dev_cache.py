"""Content-addressed diagnostic objects; never used by the receipt runner."""
import hashlib
import json
import shutil
import tempfile
from pathlib import Path

def digest(data):
    return hashlib.sha256(data).hexdigest()

def module_key(pin, module, source, deps):
    record = {"schema": "nightfall-dev-object/v2", "pin": pin, "module": module,
              "source": digest(source), "dependencies": sorted(deps.items())}
    return digest(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())

def restore(cache, key, target):
    entry = cache / key
    try:
        manifest = json.loads((entry / "manifest.json").read_text())
        files = manifest["files"]
        if manifest["key"] != key or not isinstance(files, dict) or target.name not in files:
            return False
        if any(Path(n).name != n or not n.startswith(target.name) for n in files):
            return False
        for n, h in files.items():
            f = entry / n
            if not f.is_file() or f.is_symlink() or digest(f.read_bytes()) != h:
                return False
        target.parent.mkdir(parents=True, exist_ok=True)
        for n in files:
            shutil.copyfile(entry / n, target.parent / n)
        return True
    except (OSError, ValueError, KeyError, TypeError):
        return False

def store(cache, key, target):
    if not target.is_file():
        raise ValueError("compiler did not produce expected object")
    cache.mkdir(parents=True, exist_ok=True)
    files = [f for f in target.parent.glob(target.name + "*") if f.is_file()]
    with tempfile.TemporaryDirectory(prefix=".stage-", dir=cache) as tmp:
        staged = Path(tmp) / "entry"
        staged.mkdir()
        manifest = {"key": key, "files": {}}
        for f in files:
            shutil.copyfile(f, staged / f.name)
            manifest["files"][f.name] = digest((staged / f.name).read_bytes())
        (staged / "manifest.json").write_text(json.dumps(manifest, sort_keys=True))
        final = cache / key
        if final.exists():
            shutil.rmtree(final)
        staged.rename(final)
