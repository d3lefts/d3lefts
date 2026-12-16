# 17a: diagonal Ramsey growth base < 3.424434455

Proposed theorem: limsup R(k,k)^(1/k) < 3.424434455. This replaces the
NIGHTFALL 3.426215727 candidate. It also improves the exact Gu bound
3.427085153177872…, not just the decimal in Tao's table.

## Proof change: new off-diagonal input, identical diagonal schedule

First establish Gu's original I(k,l)=0.72k+0.525l and
O(k,l)=1.066k+0.32002l by the original anti-cycle proof. Both routes
replay that step unchanged. Next use the now established I in
Gu's chain lemma (with zero additive excess) to run
H(I, 19677/100000, 348603/1000000, 192).
Writing (alpha,theta) for its terminal cut, this gives an exponent
alpha*k+theta*l for colourings at red density at least 1-X,
where X=348603/1000000.

To remove the density restriction, repeatedly take a maximum-blue-degree
blue neighbourhood while red density is less than 1-X. This reduces l by
one. If m_j is the current size, then m_j ≤ 1 + m_(j+1)/X, so after j steps
m_0 ≤ X^(-j)(m_j + X/(1−X)). This adds at most j log(1/X) + O(1) to the exponent, as in
Gu's From I to O argument. Replace theta by max(theta,log(1/X)) and
exchange the two colours. Rounding both coefficients up to multiples of
10^-12 gives the unrestricted exponent bound

    O_new(k,l) = (1053829089439*k + 324627662019*l)/10^12.

This is a different tradeoff, not simultaneous shrinkage of both
coefficients. The red coefficient decreases and the blue coefficient
increases. The original I is already proved before this refinement;
there is no new mutual-bootstrap hypothesis.

Substitute O_new for O as the seed of the *unchanged* NIGHTFALL
diagonal schedule:
    i=1044,…,1500
    p_i=1−i/3000
    s_i=69/200+(19/50)(p_i−1/2)
    S_i={j:1044≤j<i and j/3000≥s_i+1/6000}.
Both replays check all 457 diagonal rows and 78,153 weight increases.
At i=1500 any colouring can be exchanged in colour to attain the
required density; set l=k. The terminal exact exponent is recorded in
the receipts. The lower-endpoint negative control is not a claim about
the true constant: it only rejects an overstatement of this certificate.

## Offline exact replay

    sha256sum -c SHA256SUMS
    python3 replay.py
    python3 replay.py --route gu
    python3 replay.py --route kawane

Standard library only; no floating search is required or trusted.
Kawane's two outward-rounded exponential routines certify the decimal
upper bound. The main replay uses Gu’s uniform log-tail bound. The graph-theoretic and analytic lemmas are inherited from
Gu's paper. This is author-side machine verification, not outside
replay or new Lean verification. 

## Credits

- Alex Gu: analytic proof and exact checker, based on the Chen–Fan–Wang
  score, at https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/30cf991dcd247924f1c3b4f7d0eb8bae53999f50/diagonal-ramsey/paper
- Reid Ryo Kawane: original clean-room replay at https://github.com/mrsoarer-rgb/optimization-constants-replays/tree/06cf8e137608086f6bec1314662759cbb8b6d1f5/c17a-gu2026
- NIGHTFALL: diagonal schedule and new off-diagonal refinement.
  Numerical search, certificate and replay prepared with OpenAI assistance.

Exact terminal exponent: 1230936335241469/10^15, with exponential
3.42443445427833335139035125974…; 3.424434454 is refused.

## Additional arithmetic audit

Run `python3 audit_logs.py` without optimization. This reruns the Kawane
route and checks all 227,278 cached logarithm arguments with both decimal
and binary directed arithmetic. The two upper bounds on each logarithm
were at most the rational value used in the recursion. See
`audit-receipt.txt`. The two replay routes share the schedule and
parameter definitions. These are author-side checks.

Devin Wright (NIGHTFALL), 16 December 2026. Dot (OpenAI) assisted with
the search, certificate and replay. OpenAI ChatGPT assisted with the
additional logarithm audit, source checks and submission preparation.
