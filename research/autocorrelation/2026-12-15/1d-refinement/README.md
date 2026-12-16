# Signed third autocorrelation upper bound of 1.451299567136535138

Devin Wright (NIGHTFALL), 15 December 2026

The signed self-convolution witness gives exactly
382048774124505341148850746390102016000 / 263245978139648280780121651824784962507
= 1.451299567136535137115366958142… . The decimal in the heading is the ceiling at 18 places. The original patch label 1.4512995671365351 rounded down and is superseded.

Apply the signed 16-bit differences directly to [G. Du’s original witness](https://github.com/math-optimization-problems/c1d-signed-autocorrelation/tree/c86fb579e9d1d8cbc23da5520a7fedff5c702fb4), credited as Du2026-1d, under CC BY-NC-SA 4.0. The same license applies here. Of 13,107,200 heights, 12,759,824 change. The differences range from −1497 to 710 and sum to 4,033,087. The earlier 17-cell patch is unnecessary.

## Replay

Use little-endian 64-bit Linux, GCC, GMP and Python 3 with assertions enabled. In this directory run

```sh
set -e
sha256sum -c SHA256SUMS
curl -fL https://raw.githubusercontent.com/math-optimization-problems/c1d-signed-autocorrelation/c86fb579e9d1d8cbc23da5520a7fedff5c702fb4/upper-bound-exact/certificate/witness_c1d_N13107200.i64le.gz -o original.gz
python3 rebuild.py original.gz new.i64le
gcc -O2 -o gmp_kron gmp_kron_signed.c -lgmp
gcc -O2 -o ntt3 ntt3_signed.c
./gmp_kron new.i64le > gmp.txt
./ntt3 new.i64le > ntt.txt
python3 verify.py
```

The rebuild checks the source and reconstructed SHA-256 hashes. Both checkers scan all 26,214,399 interior knots. The Python check sums the deciding coefficient directly, checks the signed mass, and verifies the rounded upper bound by rational arithmetic. The two implementations are author-side checks. OpenAI ChatGPT assisted with the search, code, verification and submission.

## From integer coefficients to the continuous bound

Take the heights on equal cells of width h = 1/(2N) on [−1/4,1/4], zero outside. Each pair of cells contributes a triangular function to the self-convolution. At the knot −1/2 + (k+1)h the value is h times the sum of w_i w_j over i+j=k. Between knots it is affine, with zero exterior endpoints, so the maximum absolute value occurs at a knot. The integral is hS with S = 224818210567588296312. The unique absolute peak coefficient M = 2798208794857216854117559177661880 occurs at zero-based k = 3844621 and is positive. Dividing hM by (hS)² gives the exact ratio 2NM/S² above.
