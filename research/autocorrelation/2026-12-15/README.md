# Autocorrelation upper bounds for 1c and 1d

Devin Wright (NIGHTFALL), 15 December 2026

Run `sha256sum -c SHA256SUMS` here. Extract each archive into a separate directory and run `python3 replay.py` from that directory with assertions enabled. Each ZIP preserves the original pre-submission snapshot. Both are distributed under CC BY-NC-SA 4.0 with the license and source credits inside.

I reviewed and verified both claims, their references and supporting information. OpenAI ChatGPT assisted with the search, proof exposition, code, replay and submission. Both upper bounds are candidates pending independent verification. The included Lean source establishes Du’s earlier 1c bound only.

## 1c · Barnard–Steinerberger

[Download the certificate and source](NIGHTFALL_1c_exact_retarget_replay.zip). The proposed bound is 821534291/2000000000 = 0.4107671455. The offline Python replay checks the revised numerical inequalities. The mathematical argument transferring them to the continuum appears below.

## How the revised checks fit the proof

1. Keep the frequency and all radii from Du. Use the same periodization at
   M=821534291/2000000000. In GridTrigSoundness, replace the five scalar
   estimates for the trapezoid lower bound, far mass in passes 1 and 2, and the
   two centered second moments. The pinned formula for the deficit is
   D=1-2M(1-sin(X)/X), X=4.493409458; rational Taylor truncations enclose it.
   Use the period relation X L₀=2π to evaluate both long-arc cosine
   denominators at rational angles. Pass-2 uses J,E,V,U computed in pass2.py;
   the final moment budget is T=5414/10^9 and the square-root deficit is
   bounded by 914000/10^9. The upper bound on spike mass remains 0.44785.

2. In ConcentrationExclusion, the trapezoid and separated-arc estimates
   give a≥a₁≥J, where a₁ is the recentered short-window mass and a is the
   long-window mass. They give the quadratic
   a a₁²−(J+E)a₁+E≥0 and, for b≤a₁ with positive denominator,
   J≤ a a₁+(1−a)U/(b−V/(2bρ²)).
   Suppose a≤0.40360. For any checked right endpoint A≥a, replacing a
   by A in the quadratic gives another nonnegative quadratic value.
   Its polynomial is negative at J, so a₁, which is ≥J, lies at or
   above its larger root. The certificate initializes a rational lower
   bound b on that root. Each table step has m≥U/(b−V/(2bρ²)) and m≤b≤a₁;
   hence J≤A a₁+(1−A)m. The checked update is another lower bound on a₁.
   Every interval ends with b>A≥a, a contradiction. This replaces the
   rational certificate of Pass2Verification without changing the two
   analytic inequalities that drive it.

3. Extend region 0 down to a=0.40360. Reduce its u₀ from −191973418/10^9 to
   −191985218/10^9. Leave the other six intervals and all w,q,u₁ and
   curvature data fixed. All 5,376 integer inequalities in RegionCheckCore
   with the replacement moment budget pass, including cells with zero
   curvature penalty. As in EnvelopeSoundness, the penalized expression is
   concave in positive a, so its two endpoint bounds extend throughout
   the region. The shifted-curvature window and trig error bounds do not
   depend on the target or on u₀.

4. Replay the seven gaps in EnvelopeSoundness with the new M, T, and
   square-root cap. The gap left side after rearranging is increasing
   with a: u₀<0, u₁>0, and a−X²T/(4a) is increasing. Each strict gap
   at its region's lower endpoint is therefore enough. The covered mass
   window and these gaps feed into the same DualityContradiction argument.
   Solution's normalization then gives an integrable witnessing shift
   t∈[0,1] with integral at most M times squared mass.

## Provenance

Du's pinned Lean development (CC BY-NC-SA 4.0):
https://github.com/math-optimization-problems/c1c-barnard-steinerberger-constant/tree/c0cc0c905a12749529ed35e0da5dc05f280e0a2d
It formalizes the spike–background approach developed by Sonny and the earlier
Barnard–Steinerberger and Madrid–Ramos work. The source, original attribution
and license are included. This retarget uses AI-assisted search, computation,
and proof exposition. No new kernel or outside replay is claimed.

## 1d · Signed third autocorrelation

[Download the patch, verifiers and logs](NIGHTFALL_1d_signed_exact_replay.zip). The 17 changes to signed heights sum to zero.

Proposed upper bound: **1.451299567137330548**.
Exact witness ratio before upward rounding: 1.451299567137330547945581…
Du's exact source witness was 1.451299567137481545350034…
The improvement is about 1.51e-13, with the grid and total signed mass unchanged.

Run `python3 replay.py /path/to/witness_c1d_N13107200.i64le.gz`
or omit the path to fetch the pinned source. Requires Python 3.11+, little-endian Linux,
a GCC-compatible compiler with OpenMP and GMP development headers, about 3 GiB RAM
and 300 MiB free disk. The program verifies the compressed, raw, and patched hashes
before comparing GMP and four-prime NTT results. Original run receipts included.

The signed step function equals w_i on the i-th of N equal subintervals of [-1/4,1/4],
and zero elsewhere. Put h=1/(2N), S=sum w_i and c_k=sum_{i+j=k} w_i w_j (zero outside
the index range). Convolution is affine between consecutive knots at -1/2+(k+1)h:
each pair of cells contributes a triangular function with height h*w_i*w_j
at its center. The absolute value on each segment is bounded by its larger
endpoint absolute value, including the two exterior zero knots. Hence the ratio
is exactly 2N*max|c_k|/S^2. Both exact algorithms scan all 26,214,399 interior knots.
The positive maximum is unique, and the negative minimum has smaller magnitude.
Both verifiers also directly sum the deciding coefficient.

The NTT implementation is Du's pinned verifier, with OpenMP added only across the
independent prime transforms. The GMP checker was written separately for this
replay, using signed Kronecker substitution; the sum of squares bounds
each coefficient below half the radix. Neither verifier is a Lean proof or an
independent third-party replay. AI assistance: search, checker, and replay assembly.

Source and attribution: Du's Du2026-1d witness and NTT verifier,
https://github.com/math-optimization-problems/c1d-signed-autocorrelation/tree/c86fb579e9d1d8cbc23da5520a7fedff5c702fb4
in the 1d lineage of Van Horn and prior contributors documented on Tao's table.
Source-derived material and the sparse derivative patch are provided under the
included CC BY-NC-SA 4.0 license. Search script is included for provenance, not
required to verify the fixed result.
