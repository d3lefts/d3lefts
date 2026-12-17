# A lower bound for Brun’s constant: 1.841801696727904

Using the same corrected twin-prime data, cutoff 10^19, decade moments,
and Sorenson–Webster prefix as [Alex Gu's certificate](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/e0d28fe12260aabd03ae5b9250213e120a7ddb4f/brun-constant),
we obtain

    B > 1.8418016967279044313303331 > 1.841801696727904.

The gain over Gu’s exact endpoint 1.8418016966563875508813856 is
7.15168804489475 × 10^−11. No additional twin-prime enumeration is used.

## 1. Wheel discrepancy, with exact subwheels

Write x=p+1 for a twin-prime centre. In the blocks used, x is divisible
by 6, and x is not ±1 modulo any of the 18 primes ℓ from 5 through 71.
Let S be that prime set, P=∏_(ℓ in S)(ℓ−2), Q=6∏_(ℓ in S)ℓ.
Split S into A={5,7,11,13,17,19} and B=S\A. Use inclusion-exclusion
only over B. For each divisor d of ∏B there are 2^ω(d) terms,
each imposing j≡a mod d on j=x/6. On writing j=a+dk, the residual
constraints on k are a translation of those defined by
6 d k ≠ ±1 mod ℓ for ℓ in A. Translation does not change interval
discrepancy.

Set q=∏A=1616615, m=∏_(ℓ in A)(ℓ−2)=378675. Sort the m allowed
residues as r_0,...,r_(m−1) in [0,q). The periodic counting function
minus its mean slope has one-sided values j−m r_j/q just before
r_j and j+1−m r_j/q just after. Its oscillation Δ_d is the maximum
of the after-values minus the minimum of the before-values.
Between jumps it is decreasing; the full-period property makes
the oscillation a bound for the absolute error on any interval,
including closed endpoints. Dividing the length by 6d converts
back to the x-coordinate. Summing over inclusion-exclusion terms,
the main density is P/Q and the total interval error is at most

    Σ_d 2^ω(d) Δ_d = 25878652068445 / 1616615 ≤ 16007926 = E.

Both a direct bit sieve and an independent multiplication permutation
of a fixed wheel recompute this integer numerator. The exact subwheel
lets us use four additional sieving primes compared with Gu's spacing
formula while retaining a useful error bound.

## 2. Block means, variance, and the known moment

For one block [a,b) of larger primes, let x_i be its n centres, whose
positions lie in [a,b]. Write N=(n−E)_+, W=Q N², and D=W/(2P).
The interval count above and the layer-cake identity imply
Σ(x_i−a)≥D and Σ(b−x_i)≥D: the number of centres at one-sided distance
>t is at least max(N−Pt/Q,0). Thus for n>0 the block mean y lies
in [a+D/n,b−D/n]. For a two-sided interval around any mean y, the
same argument yields Σ(x_i−y)²≥Q² N³/(12P²) by integrating
2t·max(N−2Pt/Q,0).

Fix a positive T for a whole decade. Add 2x_i/T² to every pair, then
subtract the known decade sum of both primes divided by T², once.
The identity

    2/x_i = 2/y − 2(x_i−y)/y² + 2(x_i−y)²/(x_i y²)

gives, using x_i y²≤b³ and summing,

    Σ(2/x_i+2x_i/T²) ≥ n(2/y+2y/T²) + Q² N³/(6P²b³).

The first term is smallest at r, the clamp of T to the block's
allowed mean interval. This lower bounds the true twin-prime terms
because 1/(x_i−1)+1/(x_i+1)>2/x_i. The argument holds for any
positive T. For efficiency, choose T near the point where the
sum of twice the clamped block means, weighted by their block
counts, equals the known decade moment. The exact integer choices
are 539761541031977247 and 5402749404621432583 for the decades
starting at 10^17 and 10^18, respectively. The proof does not
depend on their attaining an optimum.

Both contributions in each block are scaled by 10^25 and floored
separately, as is the negative moment term. The two exact decade
increments are 37477580312173583189738 and 33532692556870730113593
in that scale. Adding Gu's unchanged supported prefix
1.834700669441 gives the claimed result. Terms after 10^19 are
nonnegative. All interval, moment and reciprocal computations are
exact rational/integer arithmetic; no floating-point claims are used.

## 3. Replay

Run `bash replay.sh`. It uses Python 3 with NumPy, a C++17 compiler
with GMP development headers, curl and unzip, and downloads the
original [Chaffin table archive](https://zenodo.org/records/24686577)
unless given its local ZIP path. Pass the original ZIP path as the
first argument for an offline replay. The extracted XZ input must
match the pinned SHA-256. The two wheel routines agree, and the
Python rational recurrence and separate C++/GMP checker reproduce
both decade integers and the final result. Both traversals check
block contiguity and the cumulative counts. This reuses the named
published counts, moments and prefix; it does not re-enumerate twins.

Credits: Alex Gu for the block/moment argument; Ben Chaffin for the
corrected block counts; Sorenson and Webster for the supported
finite prefix; OEIS A007508 and A118552 for the counts and sums.
OpenAI ChatGPT (Dot) assisted with the refinement and exact checks.
No Lean proof or third-party replay of this refinement is claimed.
