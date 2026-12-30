# NIGHTFALL — Spectral defect and arithmetic monodromy

30 December 2026 (UTC). Research continuation of *Affine Source Rigidity* (September 2026), the September Li/Weil kernel notes, and *Arithmetic Moment Rigidity* / *Spectral–Arithmetic Positivity* (October 2026). AI-assisted mathematical derivation; original research attribution and external review remain separate. No independent proof of RH is claimed here.

## 1. Recover the entire singularity ledger, not just visible sources

Write P(w)=sum_p p^(-w) initially for Re w>1 and A(s)=sum_p [(p−1)^(-s)−p^(-s)] for Re s>0. The September paper proves A(s)=s P(s+1)+H(s), H holomorphic on Re s>−1. In fact H(s)/s is holomorphic throughout this strip: every term (s)_k P(s+k)/k! for k≥2 contains s, and the divided series converges normally by the same exponential bound (or use the removable singularity at zero).

For Re w>0 define the single-valued meromorphic function

    D(w) = sum_{k≥1} μ(k) ζ'(kw)/ζ(kw).

It continues P'(w). On any compact in Re w≥ε>0, choose K so kε>2 for k≥K. From the absolutely convergent logarithmic derivative Dirichlet series, |ζ'(kw)/ζ(kw)|≤sum_{n≥2} Λ(n)n^(−kε)=O_ε(2^(−kε)), uniformly there. The tail is holomorphic and normally convergent; only finitely many factors can contribute poles. Each pole is simple, because ζ'/ζ at a zero has residue its multiplicity and at the pole of ζ has residue −1. Thus the local derivative of A(s)/s continues meromorphically on Re s>−1 and equals D(s+1)+(H(s)/s)'. The continuation of A/s itself can be defined along paths avoiding the discrete poles by integrating the derivative.

At a nonreal λ with Re λ>0 put m(λ)=ord_λ ζ if it is a zero, otherwise zero; there is no zeta pole on this nonreal ray. Then the residue of D at λ is exactly

    M(λ) = sum_{k≥1} (μ(k)/k) m(k λ).

This is finite, since ζ has no nonreal zeros with Re≥1 (including the classical zero-free 1-line). The residue is zero at a regular point. A local primitive is M(λ) log(w−λ)+holomorphic, by the simple-pole structure. Hence the *whole* nonholomorphic germ of A(s) at s=λ−1 equals s M(λ) log(s−(λ−1)) modulo holomorphic germs. Complete cancellation is equivalent to M(λ)=0, not just cancellation of the leading term. No separate infinite-dimensional obstruction exists within this isolated first-layer germ. Actual realizable cancellations without RH remain a different question. There is no assertion of continuation through the natural boundary Re s=−1 or of arbitrary deeper shifted layers of A.

### Theorem A — exact finite recovery under arbitrary source collisions

For every nonreal λ of positive real part,

    m(λ) = sum_{j≥1} M(j λ)/j.

Both sums are finite, as are all double sums below. Substitute the residue formula, group by n=jk, and use sum_{k|n} μ(k)=1 for n=1 and 0 otherwise:

    sum_j M(jλ)/j = sum_n m(nλ)/n sum_{k|n} μ(k) = m(λ).

Consequently an entire ray ledger is injective even when individual local germs cancel. Every zero is either directly visible or has a visible residue at a positive integer multiple: if all M(jλ)=0, then m(λ)=0. For Re λ≥1/2 the sum collapses to m(λ)=M(λ), using the zero-free Re=1 line. Functional symmetry then reconstructs the remaining half of the zero multiset from the right half. RH is equivalent to absence of nonreal poles of D in Re w>1/2 (equivalently the normalized shifted derivative in Re s>−1/2). This last criterion is classical in substance; see Chernoff (2000). It was already recovered in the December 7 PHASESHIFT session.

### Theorem B — sharp finite determination cost and uniform error radius

Fix λ and an integer N with m(jλ)=0 for j>N. Abstract the arithmetic problem to **all** nonnegative integer vectors m=(m_1,...,m_N), with observations

    M_j = sum_{k≤N/j} μ(k)m_{jk}/k,   j=1,...,N.

This is a unit-diagonal upper-triangular transformation, even without assuming anything about actual zeta zeros. For any real observations y_j with |y_j−M_j|<1/2, descending decoding is exact:

    m_j = round(y_j − sum_{2≤k≤N/j} μ(k)m_{jk}/k).

Induct from j=N. All later m_{jk} have already been recovered exactly, so the number being rounded differs from its true integer by less than 1/2. The radius is independent of N: naively applying the inverse amplifies error by the harmonic sum, but integrality and sequential recovery remove that amplification. At the closed radius 1/2, m=0 and m=e_1 yield one identical admissible observation ledger (y_1=1/2, all others zero), so this bound is sharp.

Every residue query is indispensable even if the desired target is merely m_1. For each r≤N construct a nonnegative integral competitor d^(r) with d_j=j if j divides r and zero otherwise. Its transform has M_r=r and all M_j=0 for j≠r: when j|r, the normalized value M_j/j is sum_{k|r/j} μ(k); otherwise it vanishes. Yet d_1=1, while the zero model has d_1=0. Any exact query strategy omitting coordinate r on its all-zero transcript cannot distinguish the models. Thus the exact worst-case query price is **N**, even adaptively. This is a sharp finite determination result for the unrestricted ray model, not a lower bound on the information complexity of actual zeta zeros. Additional analytic constraints (including RH itself) can collapse the model class. No independence conjecture about ordinates is used.

Four scalar/finite claims are independently Lean 4.36.0 compiled and module kernel replayed in MonodromyLedger.lean: the divisor impulse, the coordinate necessity lemma, general triangular integer uniqueness, and sharp half-radius witness. The analytic continuation and its application to zeta have written proofs but have not been end-to-end formalized. check_monodromy_ledger.py gives 10,340 exact rational round-trip/noise cases and 5,050 single-coordinate necessity witnesses.

## 2. Spectral defect is not binary: count it

The October moment criterion used the distinct upper-half-plane zero nodes

    λ_ρ = −(ρ−1/2)^2 = (γ−i(β−1/2))^2.

Let u_ρ=1/λ_ρ and w_ρ=m_ρ λ_ρ^(−α), α>1/2, principal branch. Distinct upper-half-plane zeros give distinct nodes; conjugation of nodes comes from reflection about the critical line. All nodes tend to 0, the only potential accumulation point, and are nonzero. Re λ_ρ>0 because |β−1/2|<1/2 and nontrivial zero ordinates exceed 14. Standard zero counting gives ∑|w_ρ|<∞. Real nodes correspond exactly to critical-line zeros and have positive weights. Multiplicity is absorbed in w_ρ. The real reciprocal-moment matrices are

    H_r = [ ∑_ρ w_ρ u_ρ^(i+j) ]_{0≤i,j<r}.

At α=1 this is exactly the logarithmic-moment matrix of F(z)=ξ(1/2+i√z)/ξ(1/2), −F'/F, by the paired genus-zero product. The earlier criterion required every H_r to be PSD.

### Theorem C — exact negative-index law with finite certificate degree

More generally let U be any countable bounded set of distinct nonzero complex nodes, locally finite away from zero, invariant under conjugation, with absolutely summable nonzero weights satisfying w(conj u)=conj w(u), and w(u)>0 at real nodes. For its real Hankel moments define ν_−(H_r) as the number of strictly negative eigenvalues counted with multiplicity. Then

    sup_r ν_−(H_r) = number of distinct nonreal conjugate pairs in U,

with both sides allowed to be infinite. In the zeta specialization this is the number of distinct off-critical zero quartets. It counts locations, not the multiplicities of zeros.

**Upper bound.** The quadratic form on real polynomials is Q(p)=∑ w(u)p(u)^2. A real node contributes a nonnegative term. Each nonreal pair contributes 2 Re(w(u)p(u)^2). Choose a complex square root of w(u); writing √w(u)p(u)=x+iy gives 2(x²−y²). If there are k pairs, imposing k real linear equations y=0 makes Q nonnegative on a subspace of codimension at most k. A negative-definite subspace has dimension at most k. The infinite-pair case imposes no finite upper bound.

**Constructive lower bound.** Choose any k pairs, represented by u_1,...,u_k, and choose r0>0 smaller than a=min_j |u_j|. Set V={u∈U: |u|>r0}; this finite set is conjugation-stable, m=|V|. For each j choose v_j satisfying 2 Re(w(u_j)v_j²)=−1 (for example v_j²=−1/(2w(u_j))). Let L_u(z) be the usual Lagrange basis on V. For integer M≥0 put

    p_{j,M}(z) = z^M [v_j u_j^(−M) L_{u_j}(z)
                       + conj(v_j u_j^(−M)) L_{conj u_j}(z)].

These polynomials have real coefficients. On the finite set V, p_{j,M} is zero except at u_j and its conjugate, where its values are v_j and conj(v_j). Thus the finite-node quadratic form on ∑_j b_j p_{j,M} is exactly −∑ b_j². In particular the polynomials are linearly independent.

Define explicit constants

    B_u = ∏_{v∈V,v≠u} (r0+|v|)/|u−v|,
    C_j=|v_j|(B_{u_j}+B_{conj u_j}),
    q=r0/a<1, W=∑_{u∈U\V}|w(u)|.

For |z|≤r0, |p_{j,M}(z)|≤C_j q^M. Cauchy–Schwarz gives an absolute tail-form bound

    |Q_tail(∑ b_j p_{j,M})| ≤ W (∑ C_j²) q^(2M) ∑ b_j².

Choose M with W(∑ C_j²)q^(2M)<1. This is a finite explicit degree bound (if W=0 take M=0). The full form is then strictly negative on a k-dimensional subspace of polynomials of degree ≤m−1+M. Hence ν_−(H_{m+M})≥k. Since the k selected pairs were arbitrary, the claimed equality follows, including infinite count.

**Consequence.** Every off-critical quartet entails one independent eventually detectable negative direction in the original PHASESHIFT moment representation, and a finite collection of known hypothetical off-line quartets gives a quantitative finite-dimensional detection threshold if an exterior node list and tail bound are available. This does not locate unknown off-line zeros or imply that computed positive finite blocks prove RH. Conversely a rigorous uniform bound ν_−(H_r)≤K for every r entails at most K distinct off-critical quartets. RH is the K=0 endpoint. Combined with Theorem A, the monodromy ledger retains the multiplicities that inertia intentionally forgets. The exact degree threshold adapts to the actual node spacings and tail weight, connecting October's interpolation program to December's certificate-cost framework.

`check_hankel_index.py` gives seven exact Gaussian-rational negative-subspace witnesses (degrees 15–29), each robust to any conjugate-symmetric unknown tail in |z|≤1/4 with total absolute weight ≤3. The synthetic tests are not evidence of any off-critical zeta zero. The infinite-dimensional theorem is a written proof, not a Lean-certified analytic statement. The underlying finite signature law is classical Hermite theory and relates to generalized Nevanlinna/Pontryagin negative-square methods. No global novelty is claimed; the constructive degree/tail certificate is the specific direction to compare with the literature.

## 3. One heat-time only: remove the shifted hierarchy

October's heat-time formulation used both H^0_r(t) and H^1_r(t). In the actual zeta normalization, **the first tower alone suffices**, at any fixed t0>0.

Let W(t)=∑ exp(−t λ_ρ), c_k(t)=(−1)^k W^(k)(t). The normally convergent heat series is holomorphic on Re t>0 (on compacts the γ² damping beats O(γ) imaginary growth), and W(t)→0 as t→+∞. Suppose all H^0_r(t0)=[c_{i+j}(t0)] are PSD. Hamburger's theorem gives a finite positive measure μ on R with these moments. Cauchy estimates at t0 bound c_{2n}≤C(2n)!a^(−2n) for 0<a<t0. For h<a, integrate the nonnegative even series of cosh(hx); then ∫e^(h|x|)dμ<∞. Thus μ's bilateral Laplace transform equals W(t0+u) near u=0, by Taylor coefficients.

Split μ at 0: L_+(u)=∫_{x≥0} e^(−ux)dμ(x) is analytic for Re u>−h, while L_−(u)=∫_{x<0}e^(u|x|)dμ(x) has nonnegative Taylor coefficients at zero. Near zero L_−=W(t0+u)−L_+(u); the latter extends holomorphically along the entire positive real ray. By Pringsheim's theorem the nonnegative Taylor series cannot have finite radius of convergence, as that would force a singular point on the positive real axis. Hence it is entire, and monotone convergence identifies its value for every u≥0 with the actual positive integral. The analytic continuation therefore yields W(t0+u)=L_+(u)+L_−(u)≥μ((−∞,0)) for every u≥0. Since W tends to zero, the negative mass vanishes. This establishes Stieltjes support without an assumed shifted Hankel tower; the mass at zero vanishes too.

Now take a further Laplace transform for Re z>0:

    ∫ dμ(x)/(z+x) = ∑_ρ exp(−t0 λ_ρ)/(z+λ_ρ).

The left side is holomorphic off the negative real axis. The right side is meromorphic there with nonzero residues at distinct nonreal −λ_ρ. Gaussian damping justifies normal convergence and interchange; multiplicities accumulate in the nonzero residues. Analytic continuation excludes every nonreal node. Thus RH. The converse is the ordinary positive Gram form under RH. No arithmetic proof of all-order heat positivity is supplied. This directly joins the September Pringsheim argument with the October heat moment formulation; the ingredients are classical and the result needs a priority comparison.

## 4. Return to the original three-state tropical shadow: exact information ceiling

The October 16 visualization used three labels for the boundary phase of a nonzero complex number: positive real dominant, negative real dominant, and unsigned imaginary dominant (combining +i and −i). The original four-sector local picture correctly preserved both imaginary directions geometrically, but merged them in its exported label. The question is whether even perfect three-state observation of a whole closed contour determines the enclosed zero count.

### Theorem D — arbitrary hidden winding in identical three-state boundary records

Define the label T(w) for nonzero w by +R if Re w≥|Im w|, −R if −Re w≥|Im w|, and I otherwise, taking a consistent closed real-dominant tie convention. For any positive integer m there are two entire functions whose three-state labels on the unit circle agree pointwise but whose enclosed zero counts are m and zero, respectively. Explicitly take

    f_m(z)=z^m,
    g_m(z)=exp(i(π/2 − (π/(2√2)) z^m)).

Neither has boundary zeros. Write z=e^(it). For f_m the label +R is equivalent to cos(mt)≥1/√2, −R equivalent to cos(mt)≤−1/√2, and I otherwise. For g_m its argument admits the continuous real representative θ(t)=π/2−(π/(2√2)) cos(mt), which lies strictly between zero and π. Its +R label means θ≤π/4, thus cos(mt)≥1/√2; its −R label means θ≥3π/4, thus cos(mt)≤−1/√2. The remaining phases have label I. This proves exact label agreement including ties at every boundary point, not merely on a sampling grid. Yet f_m has multiplicity m at zero and g_m never vanishes. Their argument-principle winding numbers differ by m. The target is unboundedly ambiguous under the old projection, even with infinitely many exact boundary observations, for general holomorphic functions.

**Exact repair:** retain the sign of Im w in label I, giving the four contiguous angular sectors. If two continuous nonvanishing boundary curves have identical four-sector labels, their values at each parameter lie in a common closed wedge of angle π/2, so their straight-line interpolation is never zero. This is a homotopy in the punctured complex plane C minus {0}; the winding numbers agree. Thus the refined record alone determines the total count by the argument principle for analytic functions with no poles on or inside the contour. For meromorphic functions it determines zero count minus pole count. One additional binary distinction in the merged imaginary sector is sufficient; it cannot simply be omitted on all of that sector. This is not a claim that every three-label scheme fails (three contiguous angular wedges of width <π also determine winding), nor that this generic countermodel respects the Euler product or the zeta functional equation. It exactly characterizes the information lost by the specific historical shadow.

This theorem makes the original visualization a real instance of NIGHTFALL's later recovery framework. The two admissible holomorphic functions share a complete observation fibre but have arbitrarily different targets. The new distinction is enough to repair the fibre. It is also a specific bridge from phase winding to the monodromy ledger rather than a visual analogy. It does not establish critical-line confinement or a new RH proof.

## References and provenance

- [September Affine Source Rigidity, corrected source](https://github.com/d3lefts/d3lefts/blob/d4bc231f56f7be539dab2a40e9e6cb02c1d0a2b5/research/nightfall/2026-09-affine-source-rigidity/affine_source_rigidity_v_final_corrected.tex), especially the conditional local-germ decomposition, first-layer localization, and open problems.
- [September Arithmetic Singularity Transfer](https://github.com/d3lefts/d3lefts/blob/d4bc231f56f7be539dab2a40e9e6cb02c1d0a2b5/research/nightfall/2026-09-affine-source-rigidity/arithmetic_singularity_transfer_v2.tex).
- P. R. Chernoff (2000), [A pseudo zeta function and the distribution of primes](https://pmc.ncbi.nlm.nih.gov/articles/PMC16606/), already gives a right-half-strip prime-zeta reformulation of RH. The current note extends the specific shifted ledger, not the underlying Möbius inversion.
- H. Woracek, [Entries of indefinite Nevanlinna matrices](https://www.mathnet.ru/links/7ee0dcb76ba5338797daac02ae632b3b/aa1398.pdf), §2.12, discusses generalized negative indices and pole counts, tracing them to Kreĭn–Langer. The explicit polynomial compression/tail argument above is a direct proof for the specific discrete spectral-moment class.
- [December independent GLN cone replay and quantitative prime-envelope work](https://github.com/d3lefts/d3lefts/tree/d4bc231f56f7be539dab2a40e9e6cb02c1d0a2b5/research/nightfall/external-ingestions/2026-12-30_DXRG_MATH_GLN). This independently verified GLN's exported stock-Mathlib RH cone, not our own independently derived RH proof. Using that theorem as an external input supplies PSD and absence of off-line quartets, but it is not a replacement for an independent prime-side proof of the original PHASESHIFT positivity law.
