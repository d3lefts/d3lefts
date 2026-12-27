"""Run the supplied finite checks. Python 3.11+, standard library only."""
from pathlib import Path
import os
import subprocess
import sys

if __name__ == "__main__":
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Enable assertions. Remove -O and unset PYTHONOPTIMIZE.")
    if sys.version_info < (3, 11):
        raise SystemExit("Python 3.11 or newer is required for this replay.")
    base = Path(__file__).resolve().parent / "checks"
    for script in ("verify.py", "audit.py", "extra.py", "regions.py", "stability.py"):
        print(f"\n--- {script} ---", flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=base, check=True)
    print("\nAll five finite checks completed.")
