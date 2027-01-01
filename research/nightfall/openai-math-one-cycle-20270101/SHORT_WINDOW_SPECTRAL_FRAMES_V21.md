# Short-window spectral frames for arithmetic L-functions
NIGHTFALL Research · v21 · 2027-01-01 · AI-assisted research

## Principal conclusions

* **Unconditional local asymmetric zero separation for number fields.** If two same-degree number fields have different Dedekind zeta functions, then each sufficiently high interval of length O(log log U) contains Ω(log log U) excess zero occurrences from EACH function over the other. This is untwisted, even with different discriminants, and implies both global asymmetric counts ≫T. More generally the analogous signed theorem holds for arbitrary finite-image Artin representations of equal dimension over Q, without Artin holomorphy (§10).
* **Rank-unrestricted automorphic spectral frames.** For any finite family of inequivalent unitary cuspidal GL_d representations over any number field, a single common finite-order twist makes the complete isobaric constituent lattice recoverable from actual complex zeros in EVERY sufficiently high O(log log U) window, with unbounded constituent multiplicities and Ω(log log U) adversarial insertions/deletions tolerated. Both asymmetric local counts also hold, without Ramanujan or GRH (§§8–9).
* The proof combines an inverse-window-width compact spectral filter, Rankin–Selberg residue independence, conductor equalization and exact local tags, and a strip-positive multi-prime test whose tunable prime signal overwhelms conductor differences. Prior log-log gap and symmetric linear-count results are credited. Exact priority remains provisional.
* Verification: 11 finite algebraic/positivity/robustness Lean endpoints on native Lean 4.34.1, standard axioms and independent kernel replay; 8,380 exact finite checks and 63 separate floating kernel spots. The analytic/class-field-theoretic proofs are complete written arguments using the cited classical theorems, not yet end-to-end Lean formalizations or external referee certification.

## 1. Main result (unconditional; no holomorphy conjecture)
Let M/F be any finite Galois extension of number fields, G its group and r the number of conjugacy classes. There exists a single finite-order Hecke character η of F, of odd prime order coprime to |G|, with the following property. Write Λ_i(s) for the completed Artin L-function of χ_i⊗η, where χ_1,…,χ_r are all the irreducible complex characters of G. Allow their signed divisors, including poles. Let m_i(z)=ord_z Λ_i(s). There exist effectively obtainable constants A,c,C>0 and U_0 such that, for every U≥U_0, putting H=A log log(U+e^e), the signed divisor matrix restricted to |Im z−U|≤H satisfies

    ∑_{z in window} |∑_i a_i m_i(z)| ≥ c H ||a||_2       (1)

for EVERY a∈C^r, simultaneously, with no bound on its coefficients. In particular the matrix has full column rank in every such window, not just infinitely often; the conclusion holds for every virtual character, even one with arbitrarily large positive and negative coefficients. Its signed zero/pole data in that one window permits exact recovery of all integral virtual-character multiplicities after any adversarial insertions/deletions of total multiplicity less than cH/2. The same result applies to arbitrary additive measurement errors of total absolute mass less than cH/2. The constants are independent of the virtual representation and of altitude. The measured divisor points have their full complex coordinates, not just ordinates.

There is an explicit stable linear decoder using only 2r weighted spectral sums, with error O(H^{-1}) times the total corrupted mass. Over F=Q no twist is necessary and r sums suffice (the known finite endpoint poles of the trivial character may simply be included in the explicit formula). The window contains O(H log U) points counted with total multiplicity across the finite family. The result holds unconditionally using classical Brauer induction, Hecke zero counts, Chebotarev, the explicit formula and odd-order Grunwald–Wang.

More generally the analytic proof below applies to every fixed finite family of completed meromorphic L-functions with unit-interval signed-divisor total variation O(log(3+|U|)), gamma factors with shifts fixed and a classical explicit formula, whose logarithmic prime-power coefficient vectors span the full dual coefficient space. The theorem is a local, quantitative version of spectral independence; it is not an assertion that Artin L-functions are entire.

## 2. A well-conditioned arithmetic comparison menu over an arbitrary base
Put L equal to the Galois normal closure of M/Q. For each conjugacy class c of G choose a lift g∈Gal(L/F) of a representative of c. By Chebotarev choose two distinct rational primes p_c^+,p_c^- unramified in L with rational Frobenius conjugate to g, all 2r primes distinct. Choose primes above them in L whose Frobenius is exactly g. This identifies the degree-one primes of F above each rational prime with the fixed cosets of g on Gal(L/Q)/Gal(L/F). Their associated G-Frobenius conjugacy classes agree in the two lists: on a fixed coset xGal(L/F), the element x^{-1}gx lies in Gal(L/F), and its image in G is the local Frobenius up to conjugation. The distinguished coset 1 corresponds to the chosen class c. Only degree-one primes contribute to the coefficient at the rational prime itself; all larger residue degrees contribute at higher powers.

Choose an odd prime ℓ>|G|. Prescribe unramified η values at all these degree-one places, equal to 1 everywhere except that the distinguished place at p_c^- has Frobenius value ξ=exp(2πi(ℓ−1)/(2ℓ)). Odd-order Grunwald–Wang provides one common global order-ℓ character satisfying this finite list. All data are fixed once, independently of a and U. Since ℓ does not divide |G|, the fields of η and M are linearly disjoint over F. Thus twisting any Brauer-induction expression gives nonprincipal inducing Hecke characters, and the completed signed divisors have support in the closed critical strip (indeed the open strip by the ordinary boundary nonvanishing theorem). The key exact identity, for any complex character combination χ=∑ a_iχ_i, is

    B_{p_c^+}(χ⊗η) − B_{p_c^-}(χ⊗η) = (1−ξ) χ(c),
    B_p = ∑_{v|p, f_v=1} η(Frob_v) χ(Frob_v).

Both primes have the same marked Frobenius table; no approximate equality is used. |1−ξ|≥1. The class-function norm ||χ||_G=||a||_2 satisfies ||χ||_G²=∑_c |c|/|G| · |χ(c)|², so max_c |χ(c)|≥||a||_2. Hence one of these 2r unnormalized rational-prime coefficients has modulus ≥||a||_2/2. This removes the exponentially small algebraic radix separation of v15 and does not require bounded integral coefficients. Taking differences of the approximate B values and applying the character inner product gives the reconstruction map. Over Q simply choose an unramified prime per class; then B_p=χ(c), and there is no pairing or place tag.

## 3. Height-dependent compact filter; small individual-zero leverage
For simplicity all centers in the following are log q, for finitely many integer prime powers q≥2. Fix Q≥max q and 0<δ<min(log 2/4,1/(2(Q+1))). The interval [log q−δ,log q+δ] contains no log of any other positive integer and does not meet zero. This follows from log(1+1/q)≥1/(q+1) and the analogous lower-neighbor bound.

Let n≥4 be even, b=δ/n, let g be the n/2-fold convolution of the indicator of [−b,b], and κ=(g*g)/||g||_2². Then κ is an even nonnegative C^{n−2} function supported in [−δ,δ], κ(0)=1, and κ≤1 by Cauchy–Schwarz. Write K(w)=∫κ(t)e^{wt}dt. Two exact bounds for |Re w|≤1/2 are:

    |K(w)| ≤ 2δ e^{δ/2} (n/(δ |Im w|))^n    when Im w≠0,
    ∫_R |K(a+iy)|dy ≤ 2π e^{δ/2},         |a|≤1/2.        (2)

The first follows from the exact n-fold box transform (2sinh(bw)/w)^n/||g||₂², ∫κ≤2δ and |sinh(bw)|≤e^{b/2}. The second is Plancherel applied to e^{at}g(t), since K is the square of its transform divided by ||g||₂² and g is supported on [−δ/2,δ/2]. Off-critical-line real parts are therefore handled without RH.

For H≥4n/δ and V=H/2 put

    k(t)=κ(t) sin(Vt)/(Vt),  k(0)=1,
    Ψ_{q,U}(z)=∫ k(t−log q) exp((z−1/2−iU)t)dt.

The time function under the Mellin transform is compactly supported away from 0. Its only sampled integer return is q, where it equals 1 before modulation. The Fourier average identity sin(Vt)/(Vt)=(2V)^{-1}∫_{−V}^V exp(ivt)dv and (2) imply

    |Ψ_{q,U}(z)| ≤ 2π sqrt(Q)e^{δ/2}/H = D/H                 (3)

throughout the closed strip. Importantly, this is inverse window width, not a fixed bound per occurrence. For |Im z−U|≥2^j H, j≥0, every shifted frequency has modulus at least 2^{j−1}H, so

    |Ψ_{q,U}(z)| ≤ 2δ sqrt(Q)e^{δ/2} 2^{-n(j+1)}.           (4)

The last inequality uses H≥4n/δ. A box filter alone gives a larger leverage bound; the sinc average is what permits a linearly growing number of adversarial errors in a logarithmically short window.

## 4. Truncation and gamma error
For each of the finitely many functions fix C_0 such that the total absolute signed multiplicity with imaginary part in [y,y+1] is ≤C_0 log(3+|y|) for all real y. Such constants follow from standard Hecke unit-interval zero bounds and a fixed Brauer decomposition (signed multiplicities can only decrease in total variation upon cancellation). For the general finite family assume the standard analogous zero count. For the combination a, this bound is at most C_0||a||_1 log(3+|y|), hence ≤C_0 sqrt(r)||a||_2 log(3+|y|). Counting the two tails in dyadic shells centered at U, for H≥1 the number per basis function in shell j is ≤8 C_0 2^j H [log(3+U+H)+(j+1)log2]. Summing (4), and using ∑2^{j(1−n)}≤8/7 and ∑(j+1)2^{j(1−n)}≤64/49 for n≥4, gives the conservative total error

    |tail| ≤ 48 δ sqrt(Q)e^{δ/2} C_0 sqrt(r) ||a||_2 · H 2^{-n} log(3+U+H).       (5)

For each q the explicit formula in positive-time convention gives

    −∑_z ∑_i a_i m_i(z) Ψ_{q,U}(z)
       = e^{-iU log q} (log p)/sqrt(q) B_q(a) + gamma_{q,U}(a),

where q=p^k and B_q is the rational-prime-power logarithmic-derivative trace including residue-degree weights. The conductor term vanishes because h(0)=0 and the dual reflected test vanishes on positive prime times; completed endpoint poles, if present, are included as signed divisor points. One may obtain this formula directly by shifting the Λ'/Λ contour, or by summing the Hecke explicit formulas in the Brauer decomposition. The gamma kernel on the fixed compact time support away from zero is smooth with bounded magnitude and derivative; the integral is modulated by exp(−iUt). Its contribution is O((n+H)/U)||a||₂ by integration by parts (the unmodulated bump has L¹ norm ≤2δ, and derivative L¹ norm ≤2n+2δV, using the box derivative measure and the averaged exponential representation of sinc). All constants depend only on the fixed family, Q,δ, not on a,n,H,U. In particular it is o(||a||₂) for H=O(log log U). Standard Archimedean shifts for Artin factors are 0 and 1; the same argument holds for any fixed admissible gamma factors. No analytic-continuation premise beyond classical Brauer/Hecke theory is used for Artin factors.

Choose n(U)=2 ceil(2 log_2(log(U+e^e)))+4 and H(U)=4n(U)/δ. Then n is even, H=O(log log U), and (5) is o(||a||₂), because 2^{-n}≤(log(U+e^e))^{-4}. All gamma and tail errors are uniform in a. By making U_0 large (or using the explicit bounds) the rescaled statistic

    \widetilde B_q(a) = −e^{iU log q} sqrt(q)/(log p) ∑_{z in window} (∑_i a_i m_i(z)) Ψ_{q,U}(z)

approximates B_q(a) with error ≤||a||₂/8, simultaneously at every comparison prime. We may also make this error arbitrarily small relative to ||a||₂ by increasing U_0. Since H(U)≤A log log(U+e^e), the stated theorem with that larger window follows by inclusion for the lower bound; the decoder can discard points outside the smaller constructed window. Altering constants accommodates all U≥U_0.

## 5. Frame, exact decoding and robustness
From §2 choose p with |B_p(a)|≥||a||₂/2. Then |\widetilde B_p(a)|≥3||a||₂/8. By (3), with D'=D max_q sqrt(q)/log p, the left-hand side is at most (D'/H) times the total absolute mass of the signed divisor combination in the window. Thus (1) holds with c=3/(8D') (rescale c by the fixed ratio if using a larger continuous window). This establishes a lower norm bound for every complex combination simultaneously, not just pairwise distinction.

For actual linear decoding, apply the paired-prime difference and character inner product to the \widetilde B statistics. If every B error is ≤ε||a||₂ then each class-value error has modulus ≤2ε||a||₂/|1−ξ|, and Parseval for the finite character table gives coefficient-vector ℓ² error ≤2ε||a||₂/|1−ξ|. This is an operator-norm estimate on a linear map on C^r, not a rounding argument requiring bounded coefficients. Once it is <1/2, invert this known r×r matrix exactly (or by Neumann series), at cost at most factor 2 in operator norm. This gives an actual left inverse of the window divisor data with its Lipschitz constant ≤4D'/(H|1−ξ|). Calibration uses the fixed known basis' signed divisor rows, not the unknown target. Alternatively nearest-codeword decoding with (1) needs no approximate matrix inversion: distinct integer coefficient vectors differ by Euclidean norm≥1, and their window signed-divisor data differ by total mass≥cH. Strict errors <cH/2 yield disjoint balls. This is exact recovery of *unbounded* integral multiplicities despite Ω(H) adversarial insertions, deletions or sign changes (count changed mass; a sign flip of a unit is two units). For perturbed complex coordinates the same weighted-sum procedure has explicit derivative bounds by differentiating under the compact integral; coordinate shifts must preserve the accounting of entries at the selected boundary, or be counted as deletions/insertions. No coordinate-perturbation guarantee is claimed without that accounting.

## 6. Downstream consequences for ordinary zeta functions and arithmetic equivalence
For any finite family of pairwise nonidentical ordinary Dedekind zeta functions, a pair's differing rational-prime splitting coefficient exists by uniqueness of the Euler product (also higher prime powers if needed). For a fixed linearly independent set of their permutation characters over a common normal closure, the untwisted Q version above gives full signed-divisor rank in every high window. For a difference of two nonidentical zetas, use a prime-power where their coefficients differ and the same filter; this gives ≥cH differing zero occurrences (absolute multiplicity discrepancy) in EVERY sufficiently high window of width O(log log U), regardless of whether their ordinary field presentations are known. The known simple completed poles play no role in these tails. In particular apply this to v20's carriers: equal degree, discriminant, signature and all ramified local completions, but different ζ for different Galois fields. They cannot even have closely agreeing high signed spectra in an absolute edit-mass sense. The local bound holds despite exact equality of any preassigned finite set of Euler factors. Constants depend on the pair and its first distinguishing prime-power; no uniform constant over v20's varying discriminants is asserted.

For two fields with the same degree and discriminant, the classical zero count gives N_1(T)−N_2(T)=O(log T), for positive imaginary ordinates up to T (signature contributes at most a constant to the count; keeping it equal is sufficient). Tile [T/2,T] by disjoint windows of the stated scale, or take disjoint centers separated by 2A log log(T+e^e)+1. There are ≫T/log log T such windows, each with absolute discrepancy ≫log log T. Thus the symmetric discrepancy is ≫T, and the count identity forces BOTH asymmetric discrepancies to be ≫T:

    ∑_{0<Im z≤T} max(m_1(z)−m_2(z),0) ≫ T,
    ∑_{0<Im z≤T} max(m_2(z)−m_1(z),0) ≫ T.

The same conclusion holds on the balanced real subspace of any finite family of completed L-functions where the leading degree and conductor terms in the signed zero counting formula cancel. This is an unconditional matched-invariants instance of the linear asymmetric discrepancy bound discussed in Perelli's survey Problem 7.1. It is NOT the entire Selberg class problem: different conductors can contribute O(T) net count, and without a new one-sided argument we cannot deduce both lower bounds for arbitrary pairs. The quantitative local frame is more than an existence-of-one-distinct-zero result, and is independent of assuming simple zeros.

## 7. Precedents and scope
Srinivas, Distinct zeros of functions in the Selberg class (2002), https://www.impan.pl/shop/en/publication/transaction/download/product/83372 , gives one-sided distinct-zero gaps of order log log T. Murty–Murty previously gave a linear global symmetric discrepancy estimate. Perelli's survey (2004), https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/04.pdf , §§7.5–7.9 discusses these results, the linear asymmetric problem and qualitative existence of multiplicity-vector bases. Thus neither the log-log length scale nor the global symmetric linear estimate alone is a novelty claim. The new target here is the simultaneous stable local frame, inverse-width per-zero leverage, arithmetic exact paired-prime reduction over arbitrary bases, rank in every such window and adversarial decoding of the whole unbounded virtual character lattice. The matched-invariants asymmetric consequence is recorded precisely; a targeted literature search does not establish absolute priority. More literature review is required before claiming it as a first or general solution. This is a written analytic/class-field-theoretic proof. The finite reconstruction and robustness lemmas have a separate native Lean certificate; the entire analytic argument is not yet end-to-end Lean formalized. There is no claim of solving RH, general Artin holomorphy, or a Langlands conjecture.

## 8. Stronger downstream theorem: arbitrary-rank cuspidal automorphic families
The preceding frame is not limited to finite Galois representations or to algebraic coefficient boxes. Here is a direct application to classical, genuinely infinite-image automorphic representations.

**Theorem.** Let F be any number field and π₁,…,π_r pairwise inequivalent unitary cuspidal automorphic representations of GL_d(A_F), all of the same arbitrary rank d≥1. There exists one common finite-order Hecke character η such that:

1. The completed standard L-functions of π_i⊗η have the same degree and arithmetic conductor, are entire, and satisfy the uniform frame inequality (1) in every sufficiently high log-log window, for all complex a without any coefficient bound.
2. The exact integral multiplicities of every isobaric sum of these constituents are recoverable from its ordinary zero multiset in any such window, under Ω(log log U) adversarial insertion/deletion errors. Its constituent multiplicities need not be bounded. For virtual sums use signed multiplicities instead.
3. For every nonzero real a with ∑a_i=0, the positive and negative parts of the combined zero divisor each have mass ≫T||a||₂ in [T/2,T], uniformly in a. In particular every pair of distinct twisted cuspidal representations has a linear lower bound for BOTH asymmetric zero discrepancies, without GRH, Ramanujan, a zero-density hypothesis, a simple-zero hypothesis, or Selberg orthogonality as an extra assumption.

The frame part works for unequal ranks too; the balancing conclusion requires equal rank and conductor or a corresponding cancellation of the two main zero-count terms.

**Proof of complex coefficient independence.** Fix any finite set of places S containing the ramified places of the π_i. At every v outside S write b_{i,v}(j)=∑_{k=1}^d α_{i,v,k}^j for the unnormalized local Satake trace in the unitary normalization. If a complex combination ∑_i a_i b_{i,v}(j)=0 for all v∉S and all j≥1, multiply each such relation by the corresponding power trace for the contragredient of π_k, and sum with the logarithmic derivative weights. In the common absolute convergence region this gives

    ∑_i a_i (L^S)'/L^S(s,π_i × tilde(π_k)) = 0.

The standard Rankin–Selberg theorem for cuspidal GL_d gives a simple pole at s=1 only for i=k and holomorphy and nonvanishing there for the others, including the incomplete L-functions (the deleted local factors are finite and nonzero at 1). Taking residues yields a_k=0 for every k. This uses the *proved* Rankin–Selberg pole and nonvanishing theorem, not a conjectural prime-only orthogonality estimate. Thus the local trace row vectors span C^r even after removing any finite set of places. At a fixed place, j=1,…,dr suffices for the span of its power-trace rows: each vector sequence is a linear combination of at most dr distinct nonzero exponentials α^j; their characteristic polynomial supplies a recurrence. This gives a uniform finite upper bound on the exponent needed in choosing a separating row, regardless of the selected place.

**Conductor equalization.** Choose a finite-order character η₀ of F sufficiently ramified at every rational prime below the union of the original ramified places, and at one additional rational prime. Such a character can be pulled back from Q by the idele norm: the norm of sufficiently deep principal units in a finite local extension contains an open subgroup of the rational principal units, so rational Dirichlet characters of increasing prime-power conductor have pullbacks of unbounded conductor at each of the finitely many places simultaneously. Take their product over the distinct rational primes; these local conductors do not interfere. At the additional prime ensure that none of the GL₁ twists is principal (or a pure imaginary norm power); this is automatic if it is ramified there while the original characters were unramified. For d≥2 unitary cuspidal standard L-functions are entire automatically. At each originally ramified place, the classical sufficiently-ramified twist conductor formula gives a(π_{i,v}⊗η₀,v)=d·a(η₀,v), independent of i; at originally unramified places it holds for every ramified twist. Thus the global conductors are all equal, after a common twist. For the conductor formula see Corbett, *An explicit conductor formula for GL(n) × GL(1)*, https://pure.mpg.de/rest/items/item_3161313/component/file_3161314/content , Theorem 2.6 and its highly-ramified special case. The archimedean gamma factors may differ; the leading T log T and T coefficients of the Riemann–von Mangoldt formula depend only on total degree and arithmetic conductor (and standard gamma scaling), not on the fixed gamma shifts. It follows that differences of positive-height counts are O(log T). The statements on completed entirety, functional equation and local zero counts used here are the standard theorems for unitary cuspidal GL_d, not unproved functoriality.

**A single tag preserves a full rank rational-prime matrix.** Replace π_i by π_i⊗η₀ and choose an odd prime ℓ>dr. At an arbitrary step let V⊊C^r be the span of the previously chosen rational-prime-power coefficient rows. Exclude every rational prime used previously, and every prime below the supports of η₀ and the original π_i. Coefficient independence gives a place v outside the excluded set and some j≤dr with vector b_v(j) outside V. Put p below v, f_v the residue degree, and k=f_v j. The combined rational q=p^k trace row (before scale log p/sqrt(q)) is

    B_{p,k}=∑_{w|p,f_w|k} f_w b_w(k/f_w) η₁,w(Frob_w)^{k/f_w}.

Prescribe value 1 at all w|p except allow the target v to have either value 1 or ζ_ℓ. The difference between these two possible rows is f_v(ζ_ℓ^j−1)b_v(j), outside V. They cannot both be in V; take the one outside. Repeat r steps. The prime sets are disjoint. Odd-order Grunwald–Wang supplies one common η₁ with these unramified values and trivial local character at all places below η₀'s conductor and the original conductor support. Any additional ramification of η₁ is therefore only at places where all original π_i and η₀ are unramified; their new conductors remain equal by the unramified twist formula. Take η=η₀η₁. We now have an invertible r×r rational coefficient matrix, obtained from just r distinct rational prime powers, for the fixed twisted family. This proof specifically handles place aggregation over arbitrary F; no assumption that norm-indexed Dirichlet expansions distinguish all forms over F is made.

**Apply the filter and recover the actual representation.** Let B be that invertible matrix; its smallest singular value σ>0 is fixed. Equations (2)–(5) use the same standard local zero bounds for the completed automorphic functions (cf. Lagarias, *Li coefficients for automorphic L-functions*, Theorem 2.1(4), https://aif.centre-mersenne.org/articles/10.5802/aif.2311/ ). The standard GL_d Hecke factors, arithmetic conductor and gamma factors supply the explicit formula. Pick U_0 so that the componentwise approximation norm of the spectral extraction operator is smaller than σ/(2√r). Then for every a, ||\widetilde B(a)||₂≥σ||a||₂/2, hence at least one component is ≥σ||a||₂/(2√r). By (3) the frame lower bound holds with c=σ/(2√r D'). Inversion of the calibrated finite matrix bounds reconstruction error by 2√r D'/(σ H) times mass perturbation. Ordinary zeros of each product are additive with nonnegative multiplicities, so the isobaric decomposition is recoverable exactly under strict half-distance noise even if the sum has arbitrarily many copies. (The degree and conductor of an unknown sum need not be supplied to the decoder; they are determined by the recovered multiplicities.)

Finally tile a dyadic interval [T/2,T] with ≫T/log log T disjoint short windows. The frame gives total variation ≥c' T||a||₂ uniformly. For real coefficients with sum zero, the equal-degree and equal-conductor Riemann–von Mangoldt estimates give net signed mass O(log T)||a||₁. Since positive mass = (total variation + net mass)/2 and negative mass = (total variation − net mass)/2, both are ≥c'T||a||₂/4 for T large enough uniformly in a. This proves the promised two-sided linear bound. It is for the *common twist*, not a claim that the two one-sided counts of every untwisted unequal-conductor pair have been resolved. For arbitrary F, the tag is essential to the argument; for F=Q any sufficiently ramified common twist is enough since the comparison matrix is already norm-indexed.

This is the direct downstream application: rank-unrestricted automorphic families, with the full isobaric constituent lattice determined locally from actual complex zeros after one fixed classical twist. It is not a proof of automorphy for arbitrary motives, and not an end-to-end Lean certification of the global analytic theorems. The analytic proof, including the exact conductor equalization and Rankin–Selberg independence argument, is unconditional within established GL_d theory.

## 9. Stronger still: two-sided discrepancy in EVERY short window

For the common-conductor equal-rank families in §8 (and the equal-discriminant ordinary-zeta pairs in §6), the two-sided result holds *locally*, not merely on a dyadic interval:

    ∑_{|Im z−U|≤A' log log(U+e^e)} max(∑_i a_i m_i(z),0)
           ≥ c' log log(U+e^e) ||a||₂,
    ∑_{|Im z−U|≤A' log log(U+e^e)} max(−∑_i a_i m_i(z),0)
           ≥ c' log log(U+e^e) ||a||₂,

for every real a with ∑a_i=0, simultaneously and for every sufficiently high U. For equal-invariant Dedekind zetas it applies directly without twisting. It is stronger than one distinct zero per such interval with the sign of its multiplicity difference prescribed. It also implies the global linear bound by tiling. The proof uses a second filter explicitly positive throughout the whole critical strip, rather than assuming off-line zeros are absent.

Fix k=1/2 and define the analytic kernel

    J(w)=1/cos(k w),      W_V(w)=(2V)^{-1} ∫_{−V}^V J(w+iu) du.

There are no poles in |Re w|≤1, since k=1/2. For w=a+iy, |a|≤1,
    Re J(w)=cos(ka) cosh(ky) / |cos(k(a+iy))|² > 0,
    |J(w)| ≤ sec(k) sech(ky) ≤ 2 sec(k) exp(−k|y|).
The first identity supplies genuine positivity even off the critical line. Consequently Re W_V≥0, |W_V|≤C/V everywhere in that strip by integrating the exponential, and for |y|≤V−1, Re W_V≥c₀/V by restricting the integral to |y+u|≤1. For |y|≥V, integrating the same exponential gives the sharper bound |W_V(w)|≤(C/V)exp(−k(|y|−V)). These constants are positive and absolute.

The inverse Fourier–Laplace kernel is
    h_V(t) = (1/(2k)) sech(π t/(2k)) sinc(Vt).
Indeed the Fourier transform of the first factor is sech(ky), and averaging translates multiplies by sinc(Vt). For |Re w|≤1 the bilateral Laplace integral converges absolutely and equals W_V(w) by analytic continuation from the imaginary axis. At t≠0,
    |h_V(t)| ≤ (1/k) exp(−π|t|) / (V |t|).
Thus the full prime contribution for the translated test W_V(s−1/2−iU) is O(||a||₂/V): multiply each logarithmic prime-power coefficient by q^{−1/2} h_V(±log q) and the unimodular phase. The exponential decay q^{−π} easily gives absolute convergence for fixed standard automorphic or Artin factors; for example local degree and unitary Satake bounds give coefficients at most a fixed multiple of q^{1/2} log q. The same statement holds for finite signed combinations.

Here is a contour justification which also controls the Archimedean term. Let D_a(s)=∑_i a_i Λ_i'(s)/Λ_i(s). Integrate D_a(s)W_V(s−1/2−iU) on the lines Re s=3/2 and −1/2 and subtract, closing at heights avoiding zeros. The analytic kernel is exponentially decaying at such heights; the standard logarithmic derivative bounds on zero-avoiding horizontal lines, obtained from the finite-order Hadamard expansion and unit-interval counts, make the end segments tend to zero. The residue sum consists precisely of the signed divisor weighted by W_V; known completed endpoint poles are included. Apply the functional equation to the left line: its integral becomes a right-line dual logarithmic-derivative integral with reflected test. The absolutely convergent Euler product on the right line and Fubini evaluate the prime terms using h_V(±log q) as above. For the conductor and gamma terms, the conductor contribution is identically zero in the balanced combination with common conductor. On the right line the gamma logarithmic derivatives have Stirling's expansion with a common leading logarithm depending only on total degree; that leading term cancels because all degrees agree and ∑a_i=0. The remaining gamma combination is O(||a||₂/(1+|t|)) by the fixed-shift digamma asymptotic (uniformly on the fixed vertical line; the arguments have positive real part there). The dual combination has the same bound. Since ∫ |W_V(1+iy)|dy≤C uniformly and its tails are exponentially small, integrating those remainders about heights ±U is O(||a||₂/U) when V=o(U). This proves

    |∑_z (∑_i a_i m_i(z)) W_V(z−1/2−iU)| = O(||a||₂/V + ||a||₂/U).

For real a take real parts; the weight is nonnegative and real. The absence of arbitrary sign changes in the weights is what is needed for asymmetric discrepancy. Removing points outside |Im z−U|≤2V costs at most
    O(||a||₂ V^{−1} e^{−kV} log(3+U+V)),
using the stronger exponential tail estimate and the unit-interval count (sum geometric tails; bounds on log(U+j) follow from log(U+j)≤log(U+2V+3)+j). Choose V=A₁ log log(U+e^e) with A₁ so large that V≥2H(U) and kA₁>2. Then this tail is o(||a||₂), and the full weighted net mass in that outer window is o(||a||₂).

On the inner window |Im z−U|≤H(U), inequality (1) guarantees absolute mass ≥c H(U)||a||₂, while Re W_V≥c₀/V there. Since H(U)/V has a positive lower bound, the weighted absolute mass in the outer window is ≥c₁||a||₂. It follows that each of the positive and negative weighted masses is ≥c₁||a||₂/4 for all sufficiently high U. By the upper bound C/V per occurrence, the corresponding unweighted masses are each ≥c₁V||a||₂/(4C). This proves the two local inequalities. Constants are simultaneous in a; the zero positions may be anywhere in the strip. No conjectural zero separation, simplicity or Ramanujan estimate is used.

The earlier symmetric log-log gap theorem of Srinivas and the asymmetric linear-count question in Perelli's survey are important direct precedents. The new argument gives a *linear-in-window-length* asymmetric count in the matched-degree-and-conductor case, after one classical common twist for any fixed family of cuspidal automorphic representations of arbitrary rank. We do not claim it for arbitrary unequal-conductor untwisted pairs or all abstract Selberg-class objects. Priority remains provisional pending a more extensive targeted review.

Additional primary references for §8: Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg convolutions*, https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf ; Shahidi, *On nonvanishing of L-functions* (1980), https://www.math.purdue.edu/~fshahidi/articles/Shahidi%20%5B1980%2C%203pp%5D---On%20nonvanishing%20of%20L-functions.pdf . Their exact incomplete-product statements supply the residues used in the independence proof.

## 10. Removing conductor equality: full asymmetric short-window theorem for Artin and tempered families

This final extension no longer requires equal conductor. It yields an untwisted conclusion over Q for every finite-image Artin family, and for every finite family of same-rank cuspidal automorphic representations known to be tempered at the finite unramified places. It also applies to the tagged Artin families over arbitrary F from §2. For Artin characters no holomorphy or RH assumption is required. For automorphic forms, the assertion applies unconditionally whenever finite-place temperedness is an established fact; for general GL_d it is conditional on that extra input **only in this untwisted unequal-conductor extension**. The arbitrary-rank common-twist theorem of §§8–9 remains unconditional without temperedness.

### 10.1 Analytic criterion

Consider a fixed finite family as above in the standard normalization, and real combinations a in a finite-dimensional real subspace E on which the total degree cancels. Let B_p(a) denote its rational-prime logarithmic trace (without log p). Suppose that for each a≠0 in E,

    ∑_{p unramified for the family} |B_p(a)| log p/(p+1) = ∞.       (6)

Then for every sufficiently high U, both positive and negative masses of the combined signed zero divisor in |Im z−U|≤A log log(U+e^e) are at least c log log(U+e^e)||a||₂, uniformly for all real a∈E. In particular the two asymmetric counts up to T are ≫ T||a||₂. The arithmetic conductors need not agree.

To prove the criterion, choose a common finite prime set P for which the finite sum on the left of (6) exceeds (|∑a_i log D_i|+2||a||₂)/2 for every a in E\{0}. This is possible: for each unit vector the partial sums tend to infinity, they increase with P, and they are continuous on the compact unit sphere. The conductor linear functional is bounded there. The finite-cover argument then yields one finite P valid for the entire sphere. No uniform bound over varying L-functions is claimed.

### 10.2 Positive strip test with independent prime phases

Use k=1/2, j(t)=(1/(2k))sech(πt/(2k)), so its Fourier transform is sech(ky). Let V≥1 and W₀(y)=(2V)^{-1}∫_{−V}^V sech(k(y+u)) du, the nonnegative real-axis box average. It is bounded by C/V and by (C/V)e^{−k(|y|−V)} for |y|≥V. For arbitrary real phases θ_p, form a nonnegative trigonometric polynomial

    R(y)=∏_{p∈P}(1+cos(y log p+θ_p)) = ∑_λ c_λ e^{iyλ}.

Its exponents λ are the distinct sums ∑_{p∈P} e_p log p with e_p∈{−1,0,1}, distinct by unique factorization. c_0=1, c_{log p}=e^{iθ_p}/2, c_{−λ}=conj(c_λ), and no other positive prime-power return log(p^m) occurs. Define the time function

    h_V(t)=sech(t/2) ∑_λ c_λ j(t−λ) sinc(V(t−λ)),
    Φ_V(w)=∫_R h_V(t)e^{wt}dt.

This test is analytic in a strip strictly wider than |Re w|≤1. Its real part on BOTH boundary lines Re w=±1/2 is exactly R(y)W₀(y): taking real parts inserts cosh(t/2), cancelling the factor sech(t/2). Boundary positivity extends to the whole closed strip by the harmonic maximum principle. To justify the unbounded-domain step, the finite sum and the smooth exponentially decaying time functions give uniform decay as |y|→∞ for |Re w|≤1/2 by integration by parts (at each fixed V), so use expanding rectangles. The maximum principle also bounds the real part by C_P/V on the whole strip. For |y|≥2V, use the positive harmonic barrier (C_P'/V)e^{−k(|y|−V)}cos(ka) at a=Re w, y above V or below −V. The boundary and bottom side of each half strip satisfy this bound by the estimates at the boundary and the global sup bound. At a distant closing horizontal side add a constant tending to zero, permitted by uniform decay; the maximum principle then proves the exponential tail bound for the nonnegative real part.

For the right and left contour estimates, write Φ_V as the average, with phases e^{−iuλ}, of translates of the Fourier–Laplace transforms of the fixed smooth functions sech(t/2) j(t−λ). At each |Re w|≤1 those transforms have uniformly bounded L¹ norm along vertical lines and O((1+|Im w|)^{−2}) decay by two integrations by parts. Consequently the vertical integral of |Φ_V| is bounded uniformly in V and in all θ_p, and its integrated tails beyond |y|≥U/2 are O(1/U) if V=o(U). These facts justify the contour shift exactly as in §9. For equal-degree combinations the gamma leading term cancels; the residual gamma integral is O(||a||₂/U). The conductor term need not cancel: it is h_V(0)∑a_i log D_i.

### 10.3 Main term and both signs

At all the exact frequencies λ only the single matching translated sinc survives in the limit V→∞, and all unmatched contributions are O(1/V) pointwise. In particular

    h_V(0)=j(0)+O_P(1/V),
    h_V(log p)=j(0) e^{iθ_p}/(2 cosh(log p/2))+O_P(1/V) for p∈P.

The Euler sums of the errors are O_P(||a||₂/V), not merely pointwise: for each fixed λ, at all unequal log q the difference |log q−λ| has a positive minimum (integers have no finite accumulation), and j(log q−λ) decays as q^{−π}. Multiply by sech(log q/2) and the prime weights; the resulting sum converges absolutely with a bound uniform in θ and V. The same argument handles negative frequencies in the reflected dual contribution. At λ which is not log of an integer prime power there is no resonant prime contribution. Thus the full translated explicit formula for the real signed divisor combination gives

    Re ∑_z (∑ a_i m_i(z)) Φ_V(z−1/2−iU)
      = j(0) [∑ a_i log D_i
           − 2 ∑_{p∈P} Re(B_p(a)e^{i(θ_p−U log p)}) log p/(p+1)]
          + O_P(||a||₂/V + ||a||₂/U).

The scale 2/(p+1) uses 1/(sqrt p cosh(log p/2))=2/(p+1); both the positive and reflected negative times are included. This identity uses classical explicit formulas for the completed functions, including any signed poles. It contains no unproved statement about zero locations inside the strip.

Choose θ_p=U log p−arg B_p(a), taking either value if B_p(a)=0. This makes the prime term negative and, by the choice of P, the weighted net mass at most −j(0)||a||₂ for V,U large enough. Adding π to every θ_p instead makes the main term positive of at least the same magnitude. Each choice is a separate nonnegative real-part test in the whole strip, with the same uniform constants. Put V=A₁ log log(U+e^e) with kA₁>2. As before, the unit-interval total variation bound and the exponential tail of the real part show that truncation to |Im z−U|≤2V induces o(||a||₂) error. A negative weighted net mass of magnitude ≥c||a||₂ forces at least that much weighted *negative* mass there; likewise the other phase choice forces positive mass. The upper bound C_P/V per occurrence now gives at least cV||a||₂ of each sign in every such window. This proves the criterion, including its uniformity in a. Unlike §9, the method overwhelms differing conductor constants by a finite multi-prime positive test.

### 10.4 Unconditional Artin consequence

Over Q, for any linearly independent finite collection of finite-image characters, pass to their joint finite quotient G. A nonzero combination is nonzero on some conjugacy class; Chebotarev gives a positive-density set of rational primes with that class, so (6) follows from divergence of ∑_{p in that class} log p/p. In particular take any two inequivalent finite-image representations of the same dimension over Q, even with different conductors. Apply the criterion to their difference. Their completed signed divisors have positive *and* negative discrepancy each ≫ log log U in every sufficiently high window of length O(log log U), and both discrepancies up to T are ≫T. No Artin conjecture is used: these are signed divisor statements and remain meaningful even if the L-functions have poles. For ordinary Dedekind ζ_K and ζ_L of non-arithmetically-equivalent fields of the same degree, the permutation characters of their joint normal closure are different and degree-equal, and the signed points in high windows are ordinary zeros. Hence the full asymmetric linear bound follows for every same-degree pair with unequal zeta functions, **without equal discriminant, equal functional equation, twist, or GRH**.

Over arbitrary F, the fixed single tag from §2 ensures that every nonzero complex character combination has a nonzero rational-prime trace at one of the comparison primes. This trace is determined by the rational Frobenius conjugacy class in the fixed normal closure of the compositum of M and the tag field. All primes of that class have the same trace, and have positive density. Thus (6) holds for the full tagged family. It is not necessary to equalize conductors for this Artin conclusion.

### 10.5 Tempered automorphic consequence and precise limitation

Over Q, for a finite family of inequivalent unitary cuspidal representations with known temperedness at all unramified places, Rankin–Selberg logarithmic derivatives as s↓1 give, uniformly on the unit sphere of a,
    ∑_{p} |B_p(a)|² log p/p^s = ||a||₂²/(s−1)+O(1).
Here delete a fixed finite set of bad primes. The prime-power terms with exponent ≥2 are bounded as s↓1 because the individual trace magnitudes are bounded by ranks at all those places; the pole/nonvanishing theorem supplies the simple residues. Therefore ∑_p |B_p(a)|² log p/p diverges, and boundedness |B_p(a)|≤(∑ d_i²)^{1/2}||a||₂ gives (6). This is unconditional in all established tempered cases, e.g. holomorphic cuspidal GL₂ forms over Q in unitary normalization, and Dirichlet characters. It gives, for same-rank such families with arbitrary conductors, the linear asymmetric local and global discrepancy bound with no common twist. For unrestricted cuspidal GL_d, the criterion (6) is a separate analytic requirement; the common-twist theorem in §§8–9 avoids it entirely. We have not established the full untwisted asymmetric problem for arbitrary Selberg-class functions. The precise advance over the known log-log gaps and global symmetric estimates is the multiplicity-weighted two-sided local bound and its consequent unconditional linear asymmetric bound for these arithmetic classes.
