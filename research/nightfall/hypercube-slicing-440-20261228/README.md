# NIGHTFALL seven-cube review package

This compact package accompanies 15 independently checked DRAT proof archives (4,291,733,974 bytes total). The exact result concerns maximum distinct strictly crossed edges by five affine planes in dimension seven, not the minimum plane count for full coverage. See PROOF.md.

## Reproduction

Use Python 3.11+ and install `python-sat==1.9.dev28`. Build the independent DRAT-trim checker from [commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). Source proofs generated using PySAT CaDiCaL 1.9.5 (221 cases) and standalone [Kissat 4.0.5, commit 33c079a734580d31b0b11ed1552e7579b00ffe95](https://github.com/arminbiere/kissat/tree/33c079a734580d31b0b11ed1552e7579b00ffe95) (7 cases).

1. Obtain the 15 proof ZIPs from [the public companion release](https://github.com/d3lefts/d3lefts/releases/tag/q7-440-20261228); retain filenames listed in ARCHIVE_SHA256SUMS. Verify ARCHIVE_SHA256SUMS against those files.
2. `python independent_orbit_check.py` independently re-enumerates the entire sign-orientation quotient.
3. `python robust_exact_control.py` evaluates Soiffer et al.'s published 440-edge witness using exact integers, checks the t=8 positive SAT control and uniform negative controls.
4. `python replay_archives.py --archives /path/to/archives --drat-trim /path/to/drat-trim --receipt-dir receipts --scratch /path/to/scratch` regenerates every CNF, checks the original ZIP and compressed/decompressed hashes, and verifies every DRAT certificate. Allocate several GB scratch and sufficient runtime (several hours). The script holds only one expanded proof at a time. `--hash-only` deliberately skips the logical proof check; it MUST NOT be confused with proof verification.
5. Expect exactly 228/228 unique complete classes. Any missing/repeated certificate is an error.

The archive receipt files and ARCHIVE_SHA256SUMS identify each proof archive and every orientation. The source paper and lower witness remain attributed to Soiffer et al.; the deficit-sensitive certificate proof is the NIGHTFALL contribution. Devin Wright independently reviewed the package and authorized this submission. This is an AI-assisted computational proof, not a Lean formalization or a third-party journal peer review. The archived earlier batch manifests intentionally reflect their then-partial status. The new complete receipt covers their union with the final native certificates.

Public repackaging removes redundant generator copies and normalizes local paths in solver logs. The compressed proof objects, exact input CNFs, and their raw SHA-256 receipts are byte-identical to the privately archived, checked originals. The archive manifest and ZIP SHA-256 values reflect this public packaging.
