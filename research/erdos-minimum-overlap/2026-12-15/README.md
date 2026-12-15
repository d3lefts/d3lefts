# Erdős minimum overlap (1b) · 15 December 2026

Devin Wright (NIGHTFALL) · Author-side computer verification with OpenAI ChatGPT, including Dot and Duet. Independent replay welcome. Both bounds remain starred.

Run `bash replay.sh` in this directory on a little-endian Linux system with Python 3.10–3.13 (assertions enabled), unzip, sha256sum, a C compiler with unsigned 128-bit integers and GMP headers and library. The two ZIPs are the original frozen checkpoints. Their internal results and submission notes predate the refinements below. The top-level script checks the hashes and replays the final claims. To export the final witness after extraction run `python3 final_upper.py construction.json`.

## NW2026L2 · C > 0.38068316600012

The lower archive's RETARGET.md gives the proof and attribution. Apply its same exact 149 guard rows and split tree to the tighter decimal. The geometric checker validates the baseline partition, then verifies positive margins on 65,191 final leaves. The direct checker repeats the endpoint comparisons with unexpanded secants. All row calculations and preliminary exclusions are at the fixed cap 0.380685, above the tested target. As a negative control, from lower/ run `python3 verify_direct_secant.py .38068316600013 overlay.json`. It fails at root 58731, row jpsamar_g045. This limits that receipt only.

Based on [J. P. Samar, Sam2026m](https://github.com/jsamar/erdos36-1b-lb-0380683/tree/23ee63e81a7b5b771f9b8d609e16d668f2b0cf98), Astra2026's Fourier reduction, and NW2026L's charged cellwise lift. The inherited license and checkers are in lower.zip.

## NW2026H2 · C ≤ 0.380854886794216462

The upper archive's README gives the continuous interpolation proof and upstream credits. Start with Duet's doubled grid and Dot's patch, then apply extra.json as zero-based index and signed integer increment pairs. A linear program on selected heights was refined by adding competing shifts. A first large move worsened the maximum. A smaller step with additional constraints yielded the 937 transfers recorded here. Only the resulting integer data are needed for the proof.

For N = 1,753,088 and D = 2^50 the heights lie in [0,D] with sum ND/2. GMP packing and J. P. Samar's NTT/CRT each check 3,506,175 shifts and directly recompute the unique maximum. The ratio is 423187489303478974405944337357078044 / 1111151527726453112505526214453100544, rounded upward above. The maximizing index is +504036 for g(t−s), hence −504036 for g(t+s). The final JSON SHA-256 is 73b5e9586a21a1d12405513c5e452a2d3470ec4ad2cb2e571276061c8cbdc8d7.

Derived from [J. P. Samar, Sam2026l](https://github.com/jsamar/erdos36-1b-ub-876544/tree/9bd3e7f) and Ethan Nathaniel Lee (Lee2026b). The inherited MIT notice in upper.zip also credits Andrew Barisser, Lucas (Luke) Ivers, QUANTAEGIS and Corollary Labs.
