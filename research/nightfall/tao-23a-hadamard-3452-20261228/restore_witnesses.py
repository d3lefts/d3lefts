"""Restore audited matrix data from the public source, preserving pinned receipts."""
from pathlib import Path
import hashlib,json
from replay_hadamard import get
for line in Path('full_base_receipts.jsonl').read_text().splitlines():
    r=json.loads(line)
    observed=get(r['order'])
    assert observed['png_sha256']==r['png_sha256']
    assert observed['packed_sha256']==r['packed_sha256']
    print('MATCH',r['order'],flush=True)
