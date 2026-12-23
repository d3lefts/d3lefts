# 10c: Spencer's discrepancy constant ≤ 2.7776191

For every positive integer n and every real n×n matrix A with
entries in [-1,1], the proposed bound gives a sign vector ε with
||A ε||∞ ≤ 2.7776191 √n. The exact rational coefficient is
27776191/10000000, or 0.0003809 below Gu's 2.778.

## Offline replay

    python3 replay.py
    python3 replay.py --negative  # rejects 2.7776189 with the frozen switch

The standard-library checker uses exact fractions. It reconstructs the
switch polynomial and certifies strict positivity by both rational
Bernstein subdivision and a Sturm root count. It rechecks the quartic
moment budget from the defining coefficient recurrence. Inputs are
six decimal rationals in switch.txt (T, v₀, H, a₀, a₁, a₂, in that order)
and Gu's unchanged 32 integer coefficients in coefficients.txt.
The checker supports Python 3.9 or newer.

The unchanged parts of Gu's certificate were separately replayed with
the original verifier from the code block in
[PR #843](https://github.com/teorth/optimizationproblems/pull/843);
see base-receipt.txt. Its extracted script (UTF-8, LF) has SHA-256
7d9f36c9c8372c4e248086b8f8eb3cc3137094ce41756efb300f81e69530640a.
No new Lean proof or outside replay is claimed. The source hash above excludes the terminal newline.
Devin Wright (NIGHTFALL), 16 December 2026 UTC. Dot (OpenAI) assisted with the refinement and certificate. ChatGPT assisted with replay and submission. The author personally reviewed this submission.

## Where the proof changes

Start with the theorem and §§1–8 in Alex Gu's [PR #843](https://github.com/teorth/optimizationproblems/pull/843).
The coordinate barrier, trace descent lemma, degree-31 one-sided
potential p and its Gaussian tail, and biased vertex rounding remain
unchanged. Use the original r=0.355 and γ=0.248698. Replace only the
quartic switch (a₀,a₁,a₂), the level v₀, and the switching guards (T,H).

For n≥8, v* = 1/(2n) < v₀ < r−1/n, so both descent phases still have
their required ranges. For n≤7, use n≤C√n, checked by C²>7.
The functions m(v) and b(v) still satisfy m′=v−1 and
m b′=(2+4v)b−6. The ODE for the first potential uses the new positive
initial value k(v₀)=a₂/(a₁v₀), and its algebraic trace identity is
unchanged. At v₀ set u=m(v₀)/v₀ and E=a₁u+a₂b(v₀)u².
The quartic argument gives mean weighted moment <E and individual
weighted moments ≤E/v₀. The new certificate proves

    a₀+E < v₀,
    a₀+E/v₀ < 1,
    E/v₀ < a₁H²+a₂H⁴,
    C²γ > v₀T².

Thus every switching argument z has |z|<H. The exact polynomial

    J(z²) = a₀+a₁z²+a₂z⁴ − p(T−z) − p(T+z)

has residual >1.47e−10 on [0,H²], from ten Bernstein panels.
Both T±z lie in the polynomial piece. Since the one-sided function
is decreasing and C√(γ/v₀)>T, this majorizes the new row potential
at the switch. The first two budget checks give both the needed
negative mean and the individual constraint P<1. This is exactly
Gu's §5 premise. Replace 2.778√n everywhere by C√n;
no quantity in the remaining rounding argument depends on C
apart from the definition of the strip and its margins.

## Credits

Alex Gu (proof and original coefficient data), Eriksson and Iqbal
(previous coupled-potential and coordinate-barrier improvements),
and the earlier Reis and Song method, as cited in the
[Tao registry entry](https://teorth.github.io/optimizationproblems/constants/10c.html).

## Further arithmetic cross-check

Using the polynomial implementation in Gu’s #843, substitute C and
the six switch inputs above. In coordinate_and_switch check b(v₀)>0
and use the new budget inequalities above in place of the old numeric
reporting bands. Retain the first five rows of the Section 4 table and
all Section 8 checks. Replace the two old J panels by 512 equal panels
of [0,H²]. For j from 0 through 511 check

    min(J.bernstein(15, H**2*j/512, H**2*(j+1)/512)) > Q(147,10**12)

with Q the Fraction constructor and H rational. This passed, with a
minimum coefficient of approximately 1.47112e-10. This is an additional
arithmetic check by ChatGPT, with no claim of third-party verification.
