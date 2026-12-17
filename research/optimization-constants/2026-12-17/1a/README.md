# NIGHTFALL: Sidon autoconvolution 1a upper bound, split and hat-basis polish (17 Dec 2026)

## Claim

C_1a <= 1.502664613332934035 (rounded up from the exact value below).

Exact value of the witness: 2 N M / S^2 =
17326262805240190958907751860067034734788608 / 11530359237521581226838243521375608032288987
= 1.502664613332934034964026620206...

- Nonnegative integer step function on N = 33,554,432 equal cells of [-1/4, 1/4].
- S = 47051344014854066605752 (sum of heights), M = 49570835509987423779223685817910293774 (maximum of the discrete autoconvolution h*h over all 2N-1 knots), unique, at zero-based knot 34,202,335.
- Raw witness (N little-endian uint64) SHA-256 ddd9e7a7d92bf3b05332c96d59ea84c183e8e008e06e33321e69010e9979ff1d. The ZIP holds the recipe, not the 268 MB file; replay.py rebuilds it bit for bit.

Gain: 4.087e-14 below [TirC1a2026b] (N. Tiruviluamala, PR #981, present on main at 94959b2, 1.502664613332974903*), and 9.42e-14 below our [NW2026-1a] (1.502664613333028237*). Benchmark-size, like every step on this row since [Du2026-1a].

## Why 2 N M / S^2 is an upper bound

Let f = sum_j h_j 1_{I_j} with h_j >= 0 and I_j the j-th of N cells of width d = 1/(2N) tiling [-1/4, 1/4]. Then the integral of f over [-1/4, 1/4] is d S. Since 1_I * 1_J is a tent of height d supported on two cells, f*f is piecewise linear with breakpoints at the cell-boundary sums, and its value there is d (h*h)_k. So max_t (f*f)(t) = d M, attained inside [-1/2, 1/2], and
max (f*f) / (integral f)^2 = d M / (d S)^2 = 2 N M / S^2.
Any such f gives C_1a <= 2 N M / S^2, so the whole claim reduces to the exact integers N, S, M.

## How the witness is built (what is inherited, what is new)

All steps are integer-only and each intermediate is checked by SHA-256 (RESULTS.json).

0. Inherited: G. Du's pinned N = 8,388,608 witness [Du2026-1a], our earlier zero-sum patch (patch.json), blocks of 32 summed.
1-4. Inherited, our [NW2026-1a]: four rounded affine splits, each cell w -> (w + d, w - d), d = round((a - b j/n) w / D). Gives our current N = 4,194,304 witness, 1.502664613333028237.
5-6. Inherited, [TirC1a2026b] (#981): two more affine splits with Tiruviluamala's published parameters. Gives his N = 16,777,216 witness, 1.502664613332974903. Only his parameters are used; none of his code.
7. New: one rounded cubic split, d_j = round(w_j g(j/n)), g(x) = (7121648513 + 2625148090 x - 9087109870 x^2 + 4953710864 x^3) / 10^17 (polysplit.py). Exact gain 5.28e-15 on its own.
8-9. New: two hat-basis polish rounds (applypol.py with polish_1.json, polish_2.json). Each height becomes h_j + round(h_j * num_j / (D L)), where num_j is a combination of 129 piecewise-linear hats on nodes j = b L (L = N/128) and the same hats with alternating sign (-1)^j, with 258 integer coefficients. Exact gains 3.15e-14 and 4.1e-15.

How the new coefficients were found (search code in search/, not needed for replay): the new knots of a split are C_k + C_(k-1) + 2(E_k - E_(k-1)) + Q_k + Q_(k-1) (even) and 2C_k - 2Q_k (odd), with C = w*w exact, E = w*d linear and Q = d*d quadratic in the coefficients; the cubic was chosen by Nelder-Mead on that model. For the polish, the first-order change of the bound at knot k is linear in the 258 coefficients; a cutting-plane LP minimised the maximum over all knots within 1e-13 (round 1) or 1.5e-13 (round 2) of the peak, under a box of 8e-14 or 1e-13. The search used floating point; the result does not, because the replay rebuilds the integer witness and checks it exactly. A second polish round gave only 4e-15, so we stopped there.

## Checks

- Two exact scorers over all 2N - 1 knots, agreeing on N, S, M and the peak knot: score_cs.c (GMP big-integer squaring with a carry-free 128-bit packing bound, plus a direct re-sum of the peak and a check that the knots sum to S^2) and ntt_parallel.c (four-prime 60-bit NTT with CRT reconstruction and a direct recheck of the peak). Both are author-side programs from our [NW2026-1a] package; ntt_parallel.c follows Du's NTT/CRT algorithm. They are independent methods, but two of our own checks are not outside review.
- The replay also re-derives and scores the inherited stage 4 ([NW2026-1a]) and stage 6 ([TirC1a2026b]) witnesses and gets their recorded fractions, so #981 is confirmed by both scorers here.
- Negative controls (controls.py): adding 10^12 or one unit to a cell under the peak, flipping the sign of one polish coefficient, and claiming one unit less in the 18th decimal. All four are rejected (controls.log). The one-unit edit happens to give another valid, slightly lower value; we do not claim it.

## Replay

    python3 replay.py --out=DIR
    python3 controls.py DIR

Without the path, replay.py downloads Du's pinned gzip (SHA-256 e49b06c9...e006) from
https://github.com/math-optimization-problems/c1a-sidon-autocorrelation/tree/6e48666980fb0fd65c8fb5dd04ba21a119f833e5 .
Needs little-endian Linux, Python 3 with numpy, a C compiler with 128-bit integers and OpenMP, GMP and zlib headers, about 8 GB RAM. About 3 minutes for each script on 4 cores (replay.log, controls.log).

## Licences and credit

- Du's witness is CC BY-NC-SA 4.0; everything here is derived from it and released under CC BY-NC-SA 4.0 (LICENSE).
- [Du2026-1a] G. Du, witness and NTT/CRT method. [NW2026-1a] our earlier recipe and checkers. Split method from [Geb2026xir] and [Bal2026b]. [TirC1a2026b] N. Tiruviluamala, stage 5 and 6 parameters (https://github.com/theslyprofessor/sidon-c1a-stage6/tree/bab6483554ab0de67018721966a6f48552f1419c; that repository has no licence file, so none of its files are included).

The earlier affine seventh split in [#995](https://github.com/teorth/optimizationproblems/pull/995) gave 1.502664613332970359. This cubic split starts from the same stage 6 and replaces that seventh split.

## Contribution note

Devin Wright (NIGHTFALL). AI assisted with the search, certificate preparation, implementation, replay and submission. Devin Wright reviewed and verified the result, references and supporting information. Third-party replay is welcome.
