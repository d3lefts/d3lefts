# NIGHTFALL EA36 v8 — exact weak-smoothing record and family certificate

**Date:** November 2, 2026 (user local). **Status:** internally certified strict upper-bound improvement; no Arena-eligible *score improvement* under the reported 1e-7 rule, no submission, no external human proof review. The witness itself uses 65,536 cells and satisfies the sample-count constraint.

## Exact result

- Parent v7 score: `235738606580360009788056933/618970019642690137449562112`.
- v8 score: `17394438975523211368972991474619007181031214123/45671926166590716193865151022383844364247891968`
  = `0.3808562597530065688450031142367365225962704453828038461364776464993413...`.
- Strict v8 improvement: `2703093984100625791712209400789/45671926166590716193865151022383844364247891968`
  = `5.91850226382165e-17`.
- All 65,536 exact integer heights have denominator `2^70`, sum to 32,768 exactly after normalization, and lie in `[0,1]`.
- Unique maximizing signed lag: `-23128`. The exact continuum score equals the maximum over the 131,073 signed grid events (the other two endpoint events vanish), because the overlap is piecewise affine between integer cell shifts.

## Mechanism

Let the parent v7 heights have denominator `2^37`. Apply the zero-extended symmetric five-cell average `M(x)[i]=(x[i-2]+x[i-1]+x[i]+x[i+1]+x[i+2])/5`, mixing with coefficient **`alpha=25/2^35`**. The parent is zero at the first/last two cells, so the average preserves mass; its convex mixture preserves bounds. Round heights to denominator `2^70` using the exact prescribed tie rule and restore mass by single-integer deterministic corrections on interior coordinates. `construct.py` reproduces the provided frozen heights byte-for-byte.

## Complete smoothing-family certificate

For **all** `alpha` in `[0,1]` along this same five-cell smoothing line, the score cannot improve on v7 by more than

`43819781437049166054451380118345/730750818665451459101842416358141509827966271488`

= `5.99654222995958224e-17`. This follows exactly from three quadratic lag evaluations at `-8633`, `-23128`, and `+14144`, using rational breakpoints `a=25/2^35` and `b=1/2^27`. The v8 gain lies within `7.80399661379e-19` of this bound. `family_certificate.py` verifies the derivative signs, polynomial concavity, endpoint comparisons, and gain bound using integer rational arithmetic. **Scope is only this one-dimensional family; it does not prove global or local optimality among arbitrary profiles.**

## Verification

Run `bash run_all.sh` in the extracted directory with Python 3 and C++17. `run_all.sh` recompiles the C++ six-prime number-theoretic transform, regenerates every modular residue for all signed shifts, and byte-compares to the frozen table. `independent_replay.py` independently evaluates exact packed integer cross-correlation and the different bilateral autocorrelation/prefix identity and checks all modular residues. The product of the six primes dominates every exact convolution coefficient, giving a unique Chinese remainder reconstruction. `construct.py` rebuilds the witness and `family_certificate.py` independently checks the full smoothing family. `sha256sum -c SHA256SUMS.txt` checks the immutable package files.

## Source / limitation / credit

The competitive parent construction descends from **Blob's public Einstein Arena #2643 witness**. The novel operator tested here is only a very small rational smoothing refinement, and the gain is **not** scientifically or competitively significant relative to `1e-8` (requested) or `1e-7` (reported Arena acceptance). Its reusable contribution is the exact three-lag proof that the entire associated smoothing family cannot deliver a larger gain. No Arena submission has been made. No claim of globally original theorem or independent peer review.
