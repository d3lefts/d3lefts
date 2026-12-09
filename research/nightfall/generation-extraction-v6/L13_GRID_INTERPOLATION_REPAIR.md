# L13 reciprocal-grid interpolation: source audit and a repair

This is an author-side repair of an intermediate argument, not a Lean
receipt. The exact charge in the frozen catalogue is unchanged.

The [cited Zhandry revision](https://eccc.weizmann.ac.il/report/2012/140/revision/1/download/#page=19)
bounds an inverse product in Claim 4 by the corresponding product
of `1+u` factors and then by `1+sum u`. Neither inequality is a
valid general inequality for positive u: already `1/(1-u)>1+u`
for one factor. [ECCC revision 2](https://eccc.weizmann.ac.il/report/2012/140/revision/2/download/#page=19)
prints the same step. This is a proof defect, not a counterexample to
the reciprocal-grid estimate. The necessary bound has the following repair.

## Correct coefficient bound

Let D≥2 and 1≤i,j≤D with i≠j. Write
u_ij=2 i²j²/(D³ |i²−j²|), and R_i=∏_{j≠i}(1−u_ij)⁻¹.
If i<j, monotonicity of x/(j²−x) for x<j² gives
u_ij≤2 j²(j−1)²/[D³(2j−1)]≤j²(j−1)/D³≤1−1/D.
By symmetry the same holds for i>j. For every i and j,
u_ij≤a_i/|i−j| with a_i=2 i²/[D(D+i)]≤1, since
j²/(i+j)≤D²/(i+D).

The unperturbed product is exactly
∏_{j≠i} j²/|i²−j²| = 2(D!)²/((D−i)!(D+i)!).
For example, factor |i²−j²|=(i+j)|i−j| and cancel the
factorials separately. Put W_i=(D−i)!(D+i)!/(D!)².
By the product over k=1,…,i and −log(1−x)≥x,
log W_i≥Σ_{k=1}^i (2k−1)/(D+k)≥i²/(D+i).

* If i≤D/2 then a_i≤1/3. Since −log(1−u)≤u/(1−u)≤3u/2,
  the two harmonic sums give
  log R_i≤3a_i(1+log D)=6 i²(1+log D)/[D(D+i)].
* If i>D/2 then i²/(D+i)≥D/6. On either side of i, the term
  at distance 1 has inverse at most D. For distances k≥2 use
  (1−u_ij)⁻¹≤k/(k−1), which telescopes. Thus each side costs
  at most D², so log R_i≤4 log D.

For D≥192 both cases give log R_i≤log W_i. Indeed
24 log D≤D because it holds at 192 (exp 6>192 from its terms
of order zero through six) and D−24 log D is increasing there.
This also implies 6(1+log D)≤D. For 2≤D≤191 the attached
integer-product checker verifies exactly, with no floating point,
that all relevant denominators are positive and that the complete
perturbed product α_{D,i}=2R_i/W_i is ≤2. It checks 18,335
pairs; equality occurs only at (D,i)=(2,1).

## Smaller finite cutoff for the kernel verifier

Use the same estimates but split at i=2D/3. On the lower side,
a_i≤8/15, so −log(1−u_ij)≤(15/7)u_ij. Summing each side's harmonic bound gives
log R_i≤(60/7)(1+log D)i²/[D(D+i)]. On the upper side,
i²/(D+i)≥4D/15 and the same telescoping product gives
log R_i≤4 log D. For D≥64, both log D≤D/15 and
(60/7)(1+log D)≤D hold: log 2<7/10 follows from the first five
terms of exp(7/10), so log 64<21/5<64/15, and the two differences
are increasing for D≥64. Thus the bounded integer verifier need
only cover 2≤D≤63 (2,015 coefficient pairs). The prior rational
checker already covers this interval; the new finite Lean check
does not replace the analytic proof or change the interpolation rate.

## Recovering the exact printed constant

For a real polynomial p of degree D≥2, interpolate
(p(x)−p(0))/x at λ_i=1/r_i with r_i=floor(D³/(2i²)).
Integers r_i are positive and distinct: the unrounded gaps are
1/u_ij>1. For 0<x≤λ_1 every Lagrange coefficient satisfies
|ℓ_i(x)|≤∏_{j≠i} r_i/|r_i−r_j|≤α_{D,i}≤2.
The first inequality uses x≤λ_j; the second uses the unit
floor rounding loss and r_i≤D³/(2i²).
A polynomial in [0,1] at zero and all positive reciprocal integers
then has |p(x)−p(0)|≤x Σ_i 2r_i≤ζ(2)D³ x on this range.
At any positive reciprocal x>λ_1 the target bound is already ≥1,
so boundedness settles it. Degree one is immediate by comparing
p(1) and p(0), and degree zero has zero difference. Thus the
repaired route supplies the exact π²/6 constant with no change of rate.
Still to kernel-check: the polynomial interpolation adapter, harmonic
and logarithmic estimates, and bounded integer branch; the actual
injection atom moments are a separate kernel obligation.
