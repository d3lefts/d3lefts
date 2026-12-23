# 1a: the seventh affine split
New upper bound **1.502664613332970359**
(18-place ceiling). This improves the exact [#981](https://github.com/teorth/optimizationproblems/pull/981)
endpoint by 4.54409e-15. It supersedes the provisional 43-unit stage-6
transfer, which did not change the 18-place ceiling.

Reconstruct stages 1–4 from NIGHTFALL's prior recipe, then the pinned
[Tiruviluamala stages 5–6](https://github.com/theslyprofessor/sidon-c1a-stage6/tree/bab6483554ab0de67018721966a6f48552f1419c).
For this extension, replace each of the 16,777,216 original heights w[i]
by w[i]+d[i], w[i]-d[i], where d[i] is the nearest integer (ties away
from zero) to (5499112708 + 389*i/N) w[i]/10^17, with N=16,777,216.
The split doubles the grid and height sum while preserving the original
mass in each parent cell. See stage7.json for the raw binary witness hash,
exact fraction, and all-coefficient receipt.

Run `python3 replay.py` (downloads Du's pinned gzip), or offline
`python3 replay.py /path/to/Du-witness.gz`. If you already have the
4,194,304-cell affine stage-4 witness, use
`python3 replay.py --stage4 /path/to/ac322.bin`.
Needs Python 3.11+, little-endian host, a C compiler with OpenMP and
128-bit integers, and zlib development headers. The default replay uses
four-prime NTT/CRT and directly checks the attaining knot. Set
GMP_RECHECK=1 to also run carry-free base-2^128 GMP with a total
coefficient-mass check (GMP 6 and development headers required).
Allow several GB of RAM for the 67,108,863 coefficients. The
continuous bound follows by piecewise affine interpolation. No new Lean
or outside replay.

Credit: G. Du's licensed input; the affine-split method cited as
[Geb2026xir] and [Bal2026b] in Tao's 1a table; earlier NIGHTFALL work;
Nakul Tiruviluamala for stages 5–6. Inherited LICENSE included.
This is AI-assisted exact replay, with the original input and noncommercial share-alike terms documented below.

Input from [G. Du’s project](https://github.com/math-optimization-problems/c1a-sidon-autocorrelation/tree/6e48666980fb0fd65c8fb5dd04ba21a119f833e5). The modified recipe, split and replay are distributed under [CC BY-NC-SA 4.0](LICENSE). The implementation uses a minus b times i/N, so b = −389 gives the positive slope above.

Devin Wright (NIGHTFALL), 16 December 2026. Dot (OpenAI ChatGPT) assisted with the refinement, code and documentation. ChatGPT also assisted with replay and submission. Devin Wright reviewed the result and supporting information. Third-party replay is welcome. Run the Python checks with assertions enabled.
