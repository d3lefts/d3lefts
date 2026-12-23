# A 54,784-cell upper bound for the Erdős minimum overlap constant

Devin Wright (NIGHTFALL) · 14 December 2026 · v1

The attached profile gives C₁b ≤ 0.380854886983904869, rounded upward. This is a height refinement of Ethan Nathaniel Lee’s [v1.3.0](https://doi.org/10.5281/zenodo.25204220) on the same grid. The evidence concerns this particular profile. It does not establish optimality. Automated exact checks were performed with AI assistance. We welcome independent replay.

## Reproduce the bound

From the extracted directory, run the first check with ordinary Python 3 (assertions enabled). The second uses GCC with unsigned 128-bit integers.

```sh
sha256sum -c SHA256SUMS
python3 replay_upper.py
g++ -O3 -std=c++17 directed.cpp -o directed
python3 audit.py best_54784.json
```

Compare output with upper_replay.log and direct.log. The first checker packs the two sequences into integers with 120-bit digits. Every coefficient is below 2^116, so no carries mix shifts. The second reads the raw heights and sums each directed product separately. It includes the two zero endpoints in its score-list digest. Tested with Python 3.12.16 and GCC 14.2.0 on Linux.

## Why the finite computation suffices

Use the [constant page’s convention](https://teorth.github.io/optimizationproblems/constants/1b.html). Divide [-1,1] into N = 54,784 equal cells from left to right. On cell i set f = H[i]/D and g = 1 − f, with D = 2^50. Extend both by zero outside the interval. All heights satisfy 0 ≤ H[i] ≤ D. Their sum is 30,840,650,248,233,156,608 = ND/2, so the integral of f is one.

At x = 2k/N the integral of f(t)g(t+x) equals 2S(k)/(ND²), where S(k) sums H[i](D − H[i+k]) over indices for which both entries exist. If x = 2(k+u)/N for 0 ≤ u ≤ 1, the translated cell meets the next two grid positions in proportions 1−u and u. Its contribution uses the corresponding weighted average of the values of g, including zero outside. Summing gives exactly the linear interpolation of the two neighboring overlaps. The endpoints ±2 have zero overlap. Thus all possible maxima are covered by the 109,567 interior grid shifts.

The unique maximum occurs at k = +5,952, hence x = 93/428. The runner-up is k = +12,672. The maximum of S is 13224609047320360530555638926897635. The exact overlap is

    13224609047320360530555638926897635 / 34723485241451659765797694201659392
    = 0.38085488698390486837299043809555793912616…

## Provenance

The [parent construction](https://github.com/ethanlee-png/erdos36-upper-bound/blob/440c44940d2b07815ce8b9ff39d4be6f5695bdf9/construction.json) has SHA-256 07de0775d6bcfb9c5fa12bd518dfd92abbc60ced99746d23f7b9350b95a57bb4. The new vector differs in 51,764 coordinates, with changes summing to zero. Its SHA-256 is ace4ba078dd8f05d57b62a6217dd932149934cc3b957da03c01988e499d2db09. The certificate reproduces the score from the final vector. The optimization history is outside its scope.

Credit to Ethan Nathaniel Lee, kantrarian, Andrew Barisser, Lucas (Luke) Ivers, QUANTÆGIS and Corollary Labs. Keep UPSTREAM-MIT.txt and LINEAGE.txt with the witness. The latter preserves the historical path runs/best_54784.json for the file distributed here as best_54784.json.
