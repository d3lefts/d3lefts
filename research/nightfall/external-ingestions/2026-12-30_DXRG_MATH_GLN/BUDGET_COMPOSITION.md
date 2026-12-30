# Asymmetric binary tensor budget composition and actual GLN use

The exact root-to-endpoint proof-value dependency certificate in this archive
shows that the stock Mathlib RH theorem uses the original GLN near-span
transference via the bounded-expansion and bilinear multiplication machinery.

At the audited upstream commit 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474,
[ArrayFamilies.lean 84–114](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/CostComplexityMeasures/ComplexityCalculus/ArrayFamilies.lean#L84-L114)
contains `Made.bilinear`. Line 92 obtains the existential expansion
constant; line 103 requests both input expansions at C0*H, with the
underlying scale S.sz. The improved asymmetric theorem permits 4H and
10H (times the same underlying scale) when the remaining local hypotheses
are met. The property Made quantifies over every finite cutoff multiplier,
so its unchanged asymptotic assertion does not imply a stronger RH
statement. This is an explicit finite-budget benefit inside its proof.

## Composition theorem (binary transfer model)

Let a finite rooted full binary tree represent a sequence of tensor
compositions. Assume each internal node satisfies the explicit local
dimension, entry, dictionary, and summand hypotheses of NIGHTFALL's
asymmetric bounded-expansion theorem at its assigned log height.
An output height H requires input heights 4H and 10H. Inductively label
a leaf by the product w of the 4 or 10 edge factors on its path; then
its required height is wH. The minimax multiplier C_n over all ordered
full binary trees with n leaves obeys the exact integer recurrence

    C_1 = 1,
    C_n = min_{1 <= a < n} max(4 C_a, 10 C_{n-a}).

Indeed every root split has a leaves on the factor-4 side and n-a on
the factor-10 side; minimize each subtree independently. Conversely,
combining minimizing subtrees attains each candidate maximum.

Let p be the unique positive solution of 4^{-p}+10^{-p}=1. Every full
binary tree satisfies sum_{leaves} w^{-p}=1, by replacing an internal
weight w with children 4w and 10w. If max w <= C, this gives
C >= n^{1/p}. For the converse, grow a full binary tree from weight 1,
splitting any leaf with weight <= B/10. All final weights are at most
B and greater than B/10 for B >= 10. Since the sum is 1, its leaf count
exceeds (B/10)^p. Choose B=10*n^{1/p}, then contract sibling leaves to
their parent until precisely n leaves remain, never increasing maximum
weight. Consequently

    n^{1/p} <= C_n <= 10*n^{1/p},
    p ≈ 0.38415779315417325,
    1/p ≈ 2.603097002899202.

This is an exact exponent for the stated minimax tree model, not a
lower bound on arbitrary direct n-factor tensor transference or a new
global RH conclusion. The same tree model with symmetric weights c,c
has exact minimax c^{ceil(log2 n)}. The asymptotic exponents for c=10
and c=70 are log2(10)≈3.3219281 and log2(70)≈6.1292830. The method
uses the classical unequal-letter-cost prefix tree/Kraft identity; the
specialized consequence binds the already certified NIGHTFALL 4/10
cutoffs to repeated GLN tensor construction.

Examples from exact integer recursion:

| factors | asymmetric | symmetric 10 | symmetric 70 |
|---:|---:|---:|---:|
| 3 | 40 | 100 | 4900 |
| 8 | 640 | 1000 | 343000 |
| 16 | 4000 | 10000 | 24010000 |
| 32 | 25600 | 100000 | 1680700000 |
| 64 | 160000 | 1000000 | 117649000000 |
| 256 | 6400000 | 100000000 | 576480100000000 |

No claim is made that a particular RH proof configuration has 32 tensor
factors with uniform budget hypotheses. That requires an additional
finite consumer audit. No global priority is claimed.
