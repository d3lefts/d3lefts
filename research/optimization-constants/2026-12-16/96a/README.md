# NIGHTFALL 96a: the directed-triangle threshold

**Claim.** The Caccetta–Häggkvist directed-triangle threshold satisfies
`C_96a < 0.33841` (asterisked computational bound), with the same published
Chen–Karson–Liu–Shen feedback-arc theorem as Xiang's certificate
(`beta = 1077/1250`). Thus every finite oriented graph on n vertices with
minimum out-degree at least `(33841/100000) n` contains a directed triangle.
This improves the listed 0.3385 threshold by 0.00009. As a finite corollary,
minimum out-degree ceil(n/3) suffices when n = 1 mod 3 and n <= 130,
or when n = 2 mod 3 and n <= 65.

## One-command replay

Extract the archive, then run `python3 replay.py` with Python 3.10+ (no
dependencies or network access; do not run with -O). It checks upstream
SHA-256s, applies the overlay, and runs Xiang's original bitmask evaluator
and the separately implemented textbook-density evaluator. Both rebuild
all coefficients, including the complete order-six basis verification;
both must agree exactly entry by entry before PASS. The bundled upstream
sources are unmodified; the replay driver instruments temporary copies
to emit coefficients and selects the candidate as the input of the
second checker. See `expected.json` for exact maxima and their row indices.

## What changed and why it is sound

The overlay replaces 824 signed weights of out-regularity
identities and 0 nonnegative order-six induction weights.
It leaves the basis, all 43 Cholesky blocks, all 242 feedback-arc cones,
and the coefficient scales unchanged. For the true extremal density c0,
the out-regularity identities evaluate to zero, so their multipliers
can be arbitrary rationals. Induction multipliers must stay nonnegative.
This preserves Xiang's analytic inequality F(c0, r6) >= 0 for the
extremal out-regular limit. Each graph coefficient is A_H + c B_H, and
both exact computations show B_H < 0 and A_H + (33841/100000) B_H < 0 on
all 6,583 graphs. This contradicts F(c0, r6) >= 0 if c0 >= 0.33841.
The largest coefficient crossing is 33055264224458477032/97678209788299631875 (approximately 0.338409808043164979905432461714),
on zero-based graph H_1520; equality there fails strict
negativity in the negative control. This is a cutoff of this certificate,
not a lower bound on the directed-triangle threshold.

Source and mathematical reductions: Chucheng Xiang, *Improved Out-Degree
Density Thresholds for the Caccetta–Häggkvist Conjecture via Exact-Rational
Order-6 Flag Algebra Certificates*,
https://doi.org/10.5281/zenodo.24792731 and
https://github.com/xccElephant/caccetta-haggkvist-f6/tree/9e7d378a9abc53816c71663adf40506f0a810d36 .
The upstream MIT and CC BY 4.0 notices are retained in LICENSE.
OpenAI ChatGPT (Dot) assisted with optimization, exact replays and
certificate packaging. These are author-side computational checks, not
a new Lean proof or a third-party verification.

## Suggested Tao PR wording for Work

Replace the upper-bound cell only if it still improves the current main
and no intervening stronger PR makes it redundant. Use 0.33841*.
Add a dated 96a row describing the unchanged Xiang/CKLS framework,
the rational overlay and the two exact replays; credit the pinned
upstream work and link the published replay after author review.
