"""Conservative provenance fingerprint; not a kernel certificate."""
import hashlib
import json
from pathlib import Path
import sys

def fingerprint(root: Path):
    root = Path(root)
    if root.is_symlink() or not root.is_dir():
        raise ValueError("expected real project directory")
    entries = {}
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root)
        if any(part in {".lake", "__pycache__", ".git"} for part in rel.parts):
            continue
        if p.is_symlink():
            raise ValueError(f"symlink forbidden: {rel}")
        if p.is_dir():
            continue
        if not p.is_file():
            raise ValueError(f"nonregular file: {rel}")
        entries[rel.as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    payload = json.dumps(entries, sort_keys=True, separators=(",", ":")).encode()
    return {"schema":"nightfall-input-fingerprint/v1",
            "sha256":hashlib.sha256(payload).hexdigest(), "files":entries}

if __name__ == "__main__":
    print(json.dumps(fingerprint(Path(sys.argv[1])), indent=2, sort_keys=True))
