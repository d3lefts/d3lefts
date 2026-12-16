# 55a: exact cutoff bracket for weighted unordered witness trees

Devin Wright (NIGHTFALL), 16 December 2026 UTC. [Download the archive](NIGHTFALL_55a_cutoff_replay.zip) or run [replay.py](replay.py) with Python 3. [Dyadic replay](rerun55.log), [Feng Arb replay](arb55.log) and [negative control](negative55.log) matched the bundled receipts byte for byte. The negative command intentionally exits with status 1.

Dot (OpenAI) assisted with the refinement, certificate and checks. OpenAI ChatGPT assisted with replay and submission. Devin Wright personally reviewed and verified the claims, references and supporting information.

**Candidate:** the acyclic chromatic index coefficient is at most
**3.0477660838335740** (exactly 1523883041916787/500000000000000). This is
1.664260 × 10^-10 below the listed Feng upper bound 3.047766084 as of
16 December 2026 UTC. The weighted unordered-tree test itself has its
cutoff in (3.0477660838335739, 3.0477660838335740], an interval of length
10^-16. This is not a lower bound on the acyclic chromatic index.

The bound is a refinement of the existing KLS–Rex–Feng argument, not a
new proof of its graph-probability lemma. Proof status inherits that
dependency; the new calculation has two exact computer checks, no
Lean proof and no external replay. Prepared with OpenAI assistance.

## Offline replay

    python3 replay.py
    python3 replay.py --negative  # exits nonzero, rejecting the stronger threshold

No network, third-party dependency or numerical-search output is used
by the replay. All arithmetic is exact integer arithmetic with rigorous
dyadic rounding (320-bit grid). Displayed decimal endpoints are rounded
for readability; all comparisons are made on the unreformatted endpoints.

The second upper check was an unmodified checkout of Kairui Feng's
[verifier](https://github.com/kelvinfkr/tao-55a-certificate-20261208/tree/9c7f4d3e0305c7063f2f15064fa77a30acb8915b),
using Arb, a different enumeration recurrence (multiset products
rather than logarithmic derivative), and analytic logarithmic Pólya
tails instead of parity geometric caps. To repeat from that checkout,
with the original verifier's python-flint dependency:

    python verify.py 1.0477660838335740 1.551986211873388199626 0.614961326953079024567 1.23902511436919479844 --n 127 --j 120

Its margin exceeds 5.2358e-17. Only the stdlib checker checks the lower
obstruction. See the replay receipts.

## Upper certificate

Start with the weighted witness-forest estimate of
[Rex](https://github.com/rexmhall09/acyclic-chromatic-index-bound/tree/ef9e2301be6460972904ac895094855d99619411),
which inherits [Kirousis–Livieratos–Singh, arXiv:2602.14859v1](https://arxiv.org/abs/2602.14859v1)
and their Lemma 7. Put γ=C−2, q=1−exp(−1/γ), a=1/(γq). A tree with n
nodes and i internal nodes has weight q^(n−1) a^i. The termination
argument applies if the generating function T(z,w) for rooted,
unordered trees with allowed outdegree 0 or even ≥4 converges at
z>q and w≥a. A bounded number of roots gives a finite power of T.

The cycle-index function is
Ψ(p)=exp(E) cosh(O)−1−(p₁²+p₂)/2, where E=Σ_even p_j/j,
O=Σ_odd p_j/j. It is a sum of the cycle-index polynomials for even
arity ≥4 and therefore coefficientwise nonnegative. The recursion is
T(z,w)=z(1+w Ψ(T(z,w),T(z²,w²),…)).

The certificate uses trial value y and the rational z,w printed in the
second replay command. Set r=0.687, verified bigger than z w^(1/4).
Use the exact coefficients through size N=127. For 2≤j≤J=128 set
p_j to the partial sum at (z^j,w^j) plus y r^((j−1)(N+1)); for j>J
use the envelope p₂ r^(j−2). Indeed, 4i≤n−1, so termwise
z^(jn)w^(ji)≤z^n w^i r^((j−1)n), and similarly relative to j=2.
For each parity of the Pólya sum beyond J, the full geometric tail
bound p₂ r^(J−1)/((J+1)(1−r)) is an upper bound.
The exact supersolution inequality has positive margin. Iterate the
tree recursion from zero, using coefficientwise monotonicity, the
partial count and the cap y at (z,w) to close induction. The limit
gives T(z,w)≤y.

## Obstruction to going further with this tree test

At γ=1.0477660838335739, use z=q and w=a. In all Pólya slots j≥2,
truncate to trees of size ≤127 and omit slots above 128. Any finite
tree-series value would have to satisfy F(t)≤0 at t=T(q,a), where
F(x)=q(1+a Ψ(x,p₂,p₃,…))−x for these lower Pólya slots. But on
x≥0 its second derivative is q a (exp(E) cosh(x+O)−1)≥0.
The checker brackets the minimizer at y±10^-9 by opposite derivative
signs, and uses the tangent at y to prove
min F≥F(y)−10^-9 |F′(y)|>1.7031e-16.
So T(q,a) diverges. For smaller positive γ, each weight
q^n a^i = q^(n−i) γ^(−i) is at least as large. That rules out smaller
γ for this particular certificate strategy, not for coloring graphs.

## Finite-degree consequence: a smaller additive term

The same argument with the pre-exponential probability in KLS Lemma 5
gives the palette bound ceil(C(Δ−1)+3/5) for all finite simple graphs
of positive maximum degree Δ, where C=3.0477660838335740. This never
exceeds ceil(C(Δ−1))+1. Here is the finite-degree comparison.

For d=Δ−1≥1, take K=ceil(Cd+3/5) colors. The number of available
colors after exclusions is at least K−2d. KLS Lemma 5 and the same
admissible-sequence factor d per internal node thus give
d/(K−2d) · Q^(outdegree−1), where Q=1−(1−1/(K−2d))^d.
Set x=γd≥1 and use K−2d≥x+3/5. Certainly d/(K−2d)≤1/γ.
Also log((x+3/5)/(x−2/5))≤1/x for x≥1: the difference
1/x−log((x+3/5)/(x−2/5)) has derivative with the sign of 6/25−x/5,
is positive at 1 by exp(1)>8/3, and tends to zero from above.
Consequently (1−1/(K−2d))^d≥exp(−d/x) and Q≤q. So every
finite-degree per-node factor is dominated by the one already
certified above. For Δ=1 one color suffices.

## Provenance

[Tao registry entry 55a](https://teorth.github.io/optimizationproblems/constants/55a.html).
Credits: Lefteris Kirousis, John Livieratos, Alexandros Singh (original
algorithm and witness estimate); Rex (weighted tree reduction); Kairui
Feng (sharper prior certificate). The archive contains only the new
replay and receipts, not redistributed upstream source code.
