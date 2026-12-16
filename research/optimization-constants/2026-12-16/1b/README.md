# Erdős minimum overlap, 16 December 2026

Devin Wright (NIGHTFALL). The final witness gives **C₁ᵦ < 0.380854886788635231**. Only the final patched witness is proposed for the table. The base archive documents the intermediate result ending in 232 and contains an earlier draft PR summary, superseded here.

Download all base.zip.part files, overlay.zip, replay.sh, replay.log and SHA256SUMS together. From this directory run `sh replay.sh` or `sh replay.sh /absolute/path/to/Samar/construction.json.gz`. The default downloads J. P. Samar’s pinned [Sam2026n] witness and checks its hash. Use little-endian Linux, Python 3.11+ with NumPy and assertions enabled, unzip, gzip, a C compiler supporting unsigned 128-bit integers and GMP development headers. Allow several GB of RAM.

Duet (Anthropic Claude) split Samar’s 3,506,176 cells in two and reoptimized the heights. Dot (OpenAI) changed 174 of the resulting heights with total change zero. The original MIT notices and upstream credits are included. ChatGPT assisted with the combined replay and submission.

As explained in the base README, the overlap is affine between grid knots. Both exact scans of the **patched** data cover all 14,024,703 shifts. GMP packing and a three-prime NTT give a unique maximum at k = −1,116,174 in the sum of H[i](D − H[i−k]), corresponding to x = 2,232,348 / 7,012,352 in Tao’s convention. The exact value is 108335997260103009388467743579042406793 / 284454791097971996801414710899993739264. The NTT replay here supplements the original overlay notes. No third-party replay or new Lean proof is claimed.
