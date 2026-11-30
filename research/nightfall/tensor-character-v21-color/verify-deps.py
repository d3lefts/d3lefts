import json
from pathlib import Path
import subprocess

root = Path.cwd()
manifest = json.loads((root / "lake-manifest.json").read_text())
for pkg in manifest["packages"]:
    p = root / manifest["packagesDir"] / pkg["name"]
    head = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()
    if head != pkg["rev"]:
        raise SystemExit(f"pin mismatch: {pkg['name']} {head} != {pkg['rev']}")
    changes = subprocess.check_output(["git", "-C", str(p), "status", "--porcelain", "--untracked-files=no"], text=True)
    if changes:
        raise SystemExit(f"modified tracked dependency: {pkg['name']} {changes}")
    print(pkg["name"], head)
