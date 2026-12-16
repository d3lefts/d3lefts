# A lower bound for the bidisc Bohr radius by transport of the degree-12 budget

Devin Wright (NIGHTFALL), 16 December 2026 UTC. Tao 59a, K₂ ≥ 0.302825198405.

Exact target: 60565039681/200000000000. The gain over Reid Ryo Kawane's
7471/24671 is about 1.9045e-8, just over 19% of the interval between
that lower bound and Kairui Feng's listed upper bound. Neither a
new Lean proof nor an external replay is claimed. This
refinement was prepared with OpenAI assistance.

## Replay

The only external input is Kawane's original 39 MB gzip. Download
that unchanged file from the pinned commit, or pass a local copy with `--cert PATH`:

    curl -fL 'https://raw.githubusercontent.com/mrsoarer-rgb/optimization-constants-replays/762fbc59b3cc63967b1ce7e348627f3997d77458/k12_7471_24671_cert.json.gz' -o upstream/k12_7471_24671_cert.json.gz
    python3 verify_transport.py

The Python 3.11+ verifier checks the exact SHA-256 of the gzip and of the
unmodified upstream checker before it uses either. The code runs
offline after the single pinned input is in place. Optional
`--flint` provides a second independent determinant computation
using python-flint. The flags `--negative matrix` and
`--negative radius` try, and must reject, a too-small budget and a
too-large radius, respectively. The source proof, checker and
Apache-2.0 license are included unchanged.

## Proof

Let H be holomorphic on the bidisc with positive real part and H(0)=1,
and let H_n be its homogeneous degree-n part. Set a=7471/24671 and
c_n=||H_n||₁. The analytic reduction from the Schur class to this
Herglotz class and the original matrix-cube proof are in the included
Kawane proof. The source replay checks all 88 phase blocks and the
91-by-91 main LMI at a. We reuse the phase blocks unchanged.

**1. Sharpen the old degree-12 budget at its original radius.**
Set B=0.9999980047, below Kawane's dyadic budget
B₀=4398037743839/4398046511104. Changing B₀ to B subtracts just
(B₀−B)/2 from the (0,0) entry of the main LMI, without changing any
other entry, phase block, or symmetry. The checked original LMI is
positive definite, so the modified LMI is still positive on the
90-dimensional subspace with first coordinate zero. The exact
integer-scaled determinant of the modified matrix is strictly
positive by Bareiss and FLINT. All 91 eigenvalues are therefore
positive: at most one could be nonpositive, and the positive
determinant excludes that. Weak duality now gives
Σ(n=1..12) c_n aⁿ ≤ B.

**2. Transport the weighted sum, not the matrices.**
For s>a write

    Σ(n=1..12) c_n sⁿ
      = (s/a) Σ(n=1..12) c_n aⁿ
        + Σ(n=2..12) c_n (sⁿ − s a^(n−1)).

The second sum has only nonnegative weights. Newman's discrete
Parseval bound gives c_n≤2√n. Briefly, the n-th coefficient of
H(z, e^{iθ}z) is bounded in modulus by 2. Sample at n evenly spaced
angles, shifted to align the two end coefficients. Parseval gives
an ℓ² bound of 2 on the n entries after fusing the aligned ends,
so their ℓ¹ norm, equal to c_n, is at most 2√n.

**3. Finish at the new radius.** Apply those caps to the increment
in step 2 and the full tail n≥13 at s. Through n=80 the square
roots are bounded above by exact integer square-root rounding.
For n≥81 use 2√n≤2n and sum the resulting geometric derivative
exactly. The bound at s=0.302825198405 is less than one by more
than 5.34e-12. The Schur-to-Herglotz reduction therefore yields
the claimed lower bound.

[Registry entry](https://teorth.github.io/optimizationproblems/constants/59a.html).
[Source commit](https://github.com/mrsoarer-rgb/optimization-constants-replays/tree/762fbc59b3cc63967b1ce7e348627f3997d77458).
Credits: Reid Ryo Kawane (source degree-12 certificate and replay),
G. Du, Will Kirschenman and Bassem Abi-Farah (earlier matrix-cube
certificates), and Newman (homogeneous bound).

## Additional scalar check

Run `python3 check_tail.py` for a separate exact check of step 3 using
80-bit dyadic coefficient caps through degree 48. From degree 49 use
2√n ≤ 14 + (n−49)/7 and sum this linear majorant exactly. This checks
the transport estimate only and assumes the degree-12 budget in step 1.
ChatGPT assisted with this check, replay and submission preparation.
