# Complete constructive coverage for Hadamard orders below 3452
NIGHTFALL Research, independent exact replay, 2026-12-28.

For each admissible order 1, 2, and 4, 8, ..., 3448, this package provides
a construction certificate. It establishes C_23a >= 3452 for the least
multiple of four at which a Hadamard matrix does not exist, with infinity
allowed. It does not establish nonexistence at order 3452.

The plan uses 188 explicit matrix witnesses, 249 Paley I applications,
115 Paley II applications, 310 Kronecker products, and the trivial order-1
and order-2 witnesses. The explicit matrices come from the
[Hadamard Matrix Explorer](https://www.math74.com/Hadamard/) version 78.
Each is an exact ±1 matrix decoded from a two-color PNG (uniform integer
scaling verified), not a numerical approximation. The packed binary files
use one bit per entry, MSB-first, zero padding at the end of each row.
The sign assignment is immaterial to orthogonality.

Run `python3 verify_coverage.py` offline with a C99 compiler supporting
__builtin_popcountll. The independent verifier validates the complete
order ledger, primality and prime-power hypotheses, Kronecker dependencies,
all 188 matrices' exact row distances, SHA-256, and two deliberately
corrupted controls. Classical Paley and Kronecker construction theorems
are invoked as mathematical results, not re-proved by this software.
The explicit source replay script requires Pillow, NumPy, and network
access to download the original images; their URLs and hashes are recorded.
To rerun acquisition: compile replay_hadamard.c into replay_hadamard,
then run full_hadamard_coverage.py (in a fresh directory if re-downloading).

Primary literature: Egan, Kotsireas, London and Ó Catháin,
[Recent progress in the construction of Hadamard matrices, v3](https://arxiv.org/pdf/2610.27175v3),
13 December 2026, Table 5 and Appendix A. The preceding v2 identified
eight unresolved orders below 3452 (2396, 2572, 2676, 2876, 2956, 3004,
3356, 3436); all eight are included among the exact witnesses.
Credit belongs to the original matrix constructors and Explorer curators:
Hanson (2396, 2876, 2956), Kumar (2572, 3356, 3436), Miller (2676),
and Verma (3004), as recorded by the survey and prior row.
This is independent verification and complete coverage, not a new
Hadamard construction or a resolution of the conjecture.

For the repository's source-only edition, run `python3 restore_witnesses.py`
to restore every packed matrix from the pinned source fingerprints, then
`python3 verify_coverage.py`. The complete offline ZIP (including all
packed matrices) was reviewed by Devin J. Wright, SHA-256:
`799a1588a052820bd79389ad5389db666a4129debf6f25d48de2d675e3ad50ed`.
The OFFLINE_SHA256SUMS file describes the reviewed offline ZIP, not this source-only edition. The independent verifier checks the matrix digests directly against the receipts.
