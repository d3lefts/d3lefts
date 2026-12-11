#!/usr/bin/env python3
"""Build the certificate bundle named in Appendix A, reproducibly.

    python3 make_bundle.py            # writes branch-magic-v2.2-certificates.zip and MANIFEST.sha256

The zip holds verify_all.py, checks/, logs/, the v2.2 manuscript source and PDF,
README.md, CHANGES.md and MANIFEST.sha256. Entries are sorted and carry a fixed
timestamp, so the same inputs give a byte-identical zip.
"""
import hashlib
import os
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = 'branch-magic-v2.2-certificates'
FILES = (['verify_all.py', 'README.md', 'CHANGES.md',
          'manuscript/Branch_to_Find_Magic_to_Hide_v2.tex',
          'manuscript/Branch_to_Find_Magic_to_Hide_v2.pdf']
         + sorted('checks/' + f for f in os.listdir(os.path.join(HERE, 'checks')) if f.endswith('.py'))
         + sorted('logs/' + f for f in os.listdir(os.path.join(HERE, 'logs')) if f.endswith('.log')))


def sha(path):
    with open(os.path.join(HERE, path), 'rb') as fh:
        return hashlib.sha256(fh.read()).hexdigest()


manifest = ''.join('%s  %s\n' % (sha(f), f) for f in sorted(FILES))
with open(os.path.join(HERE, 'MANIFEST.sha256'), 'w') as fh:
    fh.write(manifest)
out = os.path.join(HERE, NAME + '.zip')
with zipfile.ZipFile(out, 'w', zipfile.ZIP_DEFLATED) as z:
    for f in sorted(FILES + ['MANIFEST.sha256']):
        info = zipfile.ZipInfo('%s/%s' % (NAME, f), date_time=(2026, 12, 10, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        with open(os.path.join(HERE, f), 'rb') as fh:
            z.writestr(info, fh.read())
print(out, sha(NAME + '.zip'))
