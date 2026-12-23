# 45a: the both-active Jensen correction and finer certified log bins
Proposed strict upper bound **0.489253455114**.
Exact endpoint: 2513082204300523953367319/5136565062614701058293760
=0.48925345511369273428..., more than 2.359e-6 below the exact endpoint
of [#990](https://github.com/teorth/optimizationproblems/pull/990).

The baseline and probability model are unchanged from Salavatov [S2026c]
and [Tiruviluamala's pinned verifier](https://github.com/theslyprofessor/romanoff-c45a-mod48/tree/3b2855faa900a8fd67a4d424e6ec7018dc132981).
Within the usual 4/15 event, preserve the same two mutually exclusive
corrections and add the previously omitted event where both 331 and 673
are active. Also tighten the outward log-bin grid from 32768 to 131072.
No new primes or input distributions.

On the both-active event, let s[k] be the twelve mod-48 survivor counts
for k=0,...,11 in the surviving mod-4 class and let T=sum s[k].
Let A[c] sum s[k] over k congruent to c mod 3. Prime 673 deletes one
uniform mod-48 class k. Independently, the retained phase of 331 selects
one uniform mod-12 class c. Its five remaining possible lifts are
uniform; averaging them removes a fifth of that class, excluding the
already deleted k. Thus, before clipping at 1/2 and averaging c,k, the
coefficient is T-s[k]-(A[c]-s[k]*[k mod 3=c])/5.
Its mean is (14/15)*(11/12)*T. Jensen yields a nonnegative correction
weighted by (4/15)*(15/331)*(12/673), disjoint from the other two terms.
The correction's peak is at the clipping threshold of the mean: before
that threshold its slope is nonnegative, after it nonpositive. Thus
the lower endpoint of the gap on each log bin is attained at one of
the bin endpoints, as in the original proof.

The fine exact contributions are at least 0.00000433173684734389,
0.00000358607701060586 and 0.00000027080155481370. The coarser
G=32768 gives a separate precision check at <0.489255591. Both versions
use downward integer masses and outward-rounded bin endpoints. An
alternate direct capped-mass calculation also checks the first 4,096
positive both-active interval contributions; the existing pinned
compression is inherited, not independently recomputed end to end.

Run `bash replay.sh` (fresh checkout of the published pin), or use
`bash replay.sh /path/to/pinned-checkout`. For the coarse comparison,
set GRID=coarse. Python standard library only; fine replay can take
a few minutes. The small overlay generator verifies the input code hash
and the pinned checker verifies the four data hashes. The replay downloads the pinned source and data. Credit Salavatov for the surrogate
and Nakul Tiruviluamala for the phase refinements and existing exact
replay. AI-assisted. No outside review or new Lean proof.

Devin Wright (NIGHTFALL), 16 December 2026. Dot (OpenAI ChatGPT) assisted with the refinement, code and documentation. ChatGPT also assisted with replay and submission. Devin Wright reviewed the result and supporting information. Third-party replay is welcome. Run the Python checks with assertions enabled.
