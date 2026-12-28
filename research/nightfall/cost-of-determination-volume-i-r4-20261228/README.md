# The Cost of Determination, Volume I

*Recovery, optimal experiments and the limits of finite evidence*  
Devin J. Wright · NIGHTFALL Research · Revision 4 · 229 pages

[Read the monograph](NIGHTFALL_The_Cost_of_Determination_Volume_I_R4.pdf) · [Download the companion ZIP](NIGHTFALL_Volume_I_R4_Companion.zip) · [Browse the source](original/) · [SHA-256 checksums](SHA256SUMS)

Four reports meet all 78 requirements on the cover. Proving that three reports cannot suffice takes every row. Raise the demand to five hits per row and eight reports are needed, yet two rows can prove that price. Of the nineteen pairs that do so, just one catches every failure.

The book follows the same failed purchases through quantum marginals, abelian-group recovery and field variance. It also asks when evidence survives a hidden change and when solutions to finite lists can belong to one common realization.

| Start here | Location |
| --- | --- |
| Price, proof length and complete tests | §§1–3 |
| Hidden edits and announced erasures | §11 and Appendix H |
| Finite and countable wave tests, variance and the six-label obstruction | §§21–23, including pp. 97–98 |
| Material clocks, reconstruction and extension of states | §§28–42 |
| Programs and proof dependencies | Appendix G and [replay instructions](original/READ_FIRST.md) |

## Frozen edition

The title page carries 27 December 2026. Volume I R4 was frozen on 28 December 2026. Its revision numbering is separate from the [earlier v4 manuscript](../cost-of-determination-v4-20261227/README.md).

The PDF is the distributed copy. The standalone ZIP is byte-for-byte identical to the companion embedded in the PDF. [original/](original/) contains all 377 members, including the [internal manifest](original/SHA256SUMS) for the other 376 files. Keep the distributed PDF when citing this edition. A local TeX build can differ in its PDF metadata and credentials.

## Check the archive

From this directory, with GNU coreutils and Python 3.12 or later, verify the files and reconstruct the ZIP from the browsable sources.

```sh
set -eu
sha256sum -c SHA256SUMS
(cd original && sha256sum --quiet -c SHA256SUMS)
tmp=$(mktemp -d)
python3 -B original/evidence_kit.py "$tmp"
cmp "$tmp/NIGHTFALL_Volume_I_R4_Companion.zip" NIGHTFALL_Volume_I_R4_Companion.zip
```

## Replay the finite checks

Use Bash, Python with the [listed dependencies](original/requirements.txt), Node.js and a C++17 compiler. Run the following from this directory in a fresh shell. The [six-label calculation](original/verify/extensions/six.py) can also run on its own.

```bash
set -euo pipefail
cd original
python3 -B verify/extensions/six.py | diff -u verify/extensions/six.log -
python3 -B audit_revision.py | diff -u audit_revision.log -
bash verify.sh
```

The eight stages check finite computations, certificates and stored outputs. The optional §14 dependency check compares pinned source text. The suite does not build the upstream Lean project or certify the analytic proofs. See the [research record](original/RESEARCH.md) and [claim map](original/graph.csv) for scope.
