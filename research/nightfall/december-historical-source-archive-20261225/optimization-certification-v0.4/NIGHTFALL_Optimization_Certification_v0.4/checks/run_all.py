"""Run all archived checks under the current Python with assertions enabled."""
from pathlib import Path
import hashlib
import subprocess
import sys
from platform import python_version

base=Path(__file__).resolve().parent
print("Python",python_version(),flush=True)
for name in ("check_thresholds.py","check_profiles.py","check_arrangement.py","check_windows.py","check_overlap.py","check_transfer.py","check_saturation.py","build_complex.py","check_topology.py","check_small.py","check_scans.py","check_unified.py","check_dilation.py"):
    path=base/name
    print("\n",name,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    subprocess.run([sys.executable,"-I",str(path)],cwd=base,check=True)
print("\nPASS all bundled finite checks",flush=True)
