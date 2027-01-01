# NIGHTFALL v15 — Finite spectral determination of Galois representations

Devin J. Wright · NIGHTFALL Research · AI-assisted research, 1 January 2027.

## 1. Unconditional theorem: arbitrary number fields and all finite-image Galois representations

Fix a number field F of degree h, a finite set S of rational primes, positive integers D,d, and a positive real a. Let R(F,S,D,d) be the family of continuous complex representations ρ of the absolute Galois group G_F with finite images of order at most D, dimension at most d, and unramified away from places above S. No irreducibility, solvability, monomiality, automorphy, or Artin holomorphy assumption is imposed.

There exist one finite-order character η of G_F, one nonnegative smooth scalar profile f supported in (0,a), an even integer n≥4, a finite computable height T, and explicit ε>0 such that a single complex observable
    Y_T(ρ) = − Σ_{|Im z|≤T} ord_z Λ(s,ρ⊗η) · Φ(z),
    Φ(z) = ∫_R f^{*n}(t) exp((z−1/2)t) dt
determines ρ up to isomorphism, even with measurement error strictly less than ε. The sum uses the signed divisor of the completed Artin L-function: zeros count positively, poles negatively, and off-line zeros and poles are allowed. The construction also recovers every marked local Euler polynomial at all primes in a prescribed finite menu simultaneously. It has one repeated homogeneous profile, not separately chosen profiles at each local place. No RH, GRH, Artin conjecture, Langlands conjecture or arithmetic tensor curve realization theorem enters the conclusion.

**Corollary (ordinary zeros suffice for Galois field extensions).** For every finite Galois extension M/F of degree at most D unramified outside S, use the regular representation of Gal(M/F) (take d=D). Then L(s,ρ⊗η)=L_M(s,η∘N_{M/F}) by Artin induction/class field theory. Since η has prime order ℓ>D, its restriction to G_M is nontrivial. This completed Hecke L-function is entire and the observable uses ordinary zeros only. The kernel of the recovered regular representation is precisely G_M. Thus one finite, noisy homogeneous spectral reading of this Hecke L-function identifies the entire unknown Galois extension of F, not merely elliptic-curve isogeny classes or the field's discriminant. For nonnormal extensions, a permutation character may fail to distinguish Gassmann-equivalent fields; no such claim is made.

## 2. Effective uniform Frobenius comparison menu

For any two members, the compositum of their kernel fields is Galois over F, degree at most D², unramified away from S. A conservative discriminant bound (Achter's Lemma 1.1) for a Galois extension of F with relative degree at most U, ramified only above S, is
    Δ(F,S,U)=max(2,|disc F|)^U (U · ∏_{p∈S} p^h)^(Uh).
Ahn–Kwon's unconditional Chebotarev bound provides a prime ideal of F of **rational-prime norm**, unramified in that compositum, representing every conjugacy class, with norm at most X=ceil(Δ(F,S,D²)^12577). For the degenerate case where the compositum is Q, use p=2 to detect the dimension of trivial representations. No exclusion of primes above S is necessary since we sample them too, and the Chebotarev representative is unramified in the joint field. Thus matching the traces at every degree-one place above p≤X implies the characters on the joint finite quotient coincide. Semisimplicity over C and finite group character theory imply representation isomorphism.

Take the finite rational prime menu P containing all primes ≤X and S and any finite additional places whose local factors one wants. For each p∈P include q=p^k for 1≤k≤dh. This suffices to reconstruct degree≤d Euler factors at all places above p, including higher residue degrees and ramified places. Let q_1,...,q_m be the distinct entries and Q=max_j q_j. The menu is independent of the representations to be distinguished.

## 3. Simultaneous place tags over arbitrary F

Let E=lcm(1,...,D). All finite-image representation traces, including traces on inertia-fixed subspaces, are algebraic integers in K₀=Q(ζ_E), with every conjugate of absolute value ≤d. Pick an odd prime ℓ>max(D,dh,h²) and number the places v above each p by distinct i_v∈{1,...,h}. At each sampled place prescribe an unramified local character value η_v(Frob_v)=ζ_ℓ^(f_v i_v), with f_v=[k_v:F_p]. Odd-order Grunwald–Wang produces a single global order-ℓ character with all these specifications. It is chosen independently of ρ; it can be found by exact ray class group enumeration until the prescribed Frobenius values hold. The construction may ramify at additional untested primes. This is an ordinary finite-order character, not the Tate cyclotomic character.

Define
    A_{p,k}(ρ)=Σ_{v|p,f_v|k} f_v · ζ_ℓ^(k i_v) · tr(ρ(Frob_v)^(k/f_v) | V^{I_v}).
The local η is unramified at all sampled places, so the invariants are the same as for ρ. All A lie in O_K with K=Q(ζ_{Eℓ}), field degree r=φ(E)(ℓ−1), and every conjugate bounded by hd (sum of the residue degrees above p is at most h, even at ramified primes). For fixed k≤dh<ℓ, the residues k i_v are distinct and nonzero modulo ℓ. Because (E,ℓ)=1, the cyclotomic compositum degree gives minimal polynomial Φ_ℓ over K₀ of degree ℓ−1. The ℓ−1 powers ζ_ℓ,...,ζ_ℓ^(ℓ−1) are linearly independent over K₀ (multiply by ζ_ℓ^(-1) and use the minimal polynomial). Hence the exact A_{p,k} determines every individual marked trace in its sum. For each v above p, take k=f_v j, j=1,...,d (≤hd); Newton identities reconstruct the inverse local Euler factor with zero padding to dimension d. In particular this recovers all degree-one traces for §2. The Artin formula's centered positive prime atom at log q=p^k has mass
    (log p)/√q · A_{p,k}.

## 4. New general mechanism: mixed prime-power convolution packing without aliasing

V14 used exponents 1 and 2, so a mixed pulse could never land at a genuine prime-power center. For unrestricted local Euler degree, that premise fails: a p pulse and p³ pulse can mix into p². Rather than ignore these mixed terms, encode **every multiplicity pattern** as a different algebraic digit.

Choose an even n≥4 with log Q<na. Put base D₀=n+1, J(e)=Σ_{j=0}^{m−1} e_j D₀^j for nonnegative counts e_j summing to n. The codes J(e) are distinct by base-D₀ expansion. Let Jmax=n D₀^{m−1}; every J(e)≤Jmax. Choose integer B=2hd n!+1 and define the positive amplitudes
    c_j=(√q_j/log p_j)^(1/n) B^(−D₀^j),     C=Σ_j c_j.
For δ>0 chosen below min(log 2/4,na−log Q,1/[2n(Q+1)^n]) and later the noise-dependent bound, write r₀=δ/n. Take an even nonnegative smooth bump b with support [−r₀,r₀], peak 1, positive near zero; the explicit exp bump used in v14 has ∥b'∥₁=2 and ∫b≥r₀/2. Put Kconv=b^{*n}(0)>0, κ=b^{*n}/Kconv. Cauchy–Schwarz on the even convolution half implies 0≤κ≤1, κ(0)=1 and support [−δ,δ]. Thus ∫κ≤2δ and Kconv≥(r₀/2)^n/(2δ).

Define the **one** profile
    f(t)=Kconv^(−1/n) Σ_j (c_j/C) b(t−log(q_j)/n).
It is supported in (0,a). For hₙ=f^{*n}, the coefficient of the κ bump for counts e is the multinomial coefficient M_e=n!/∏ e_j! times C^(−n) ∏ c_j^{e_j}, and the center is log A/n, A=∏ q_j^{e_j}≤Q^n. An atom at log p^k is hit if and only if A=p^(kn): all participating entries involve the same rational prime p and the average of their exponents is the integer k. Otherwise the gap is at least 1/[n(Q^n+1)] by comparison of distinct positive integers (log consecutive integers), exceeding δ. Every hit is therefore an atom in the menu (all exponents 1,...,hd are included). Mixed bumps may overlap each other without issue.

At any such hit the product of the normalizing factors exactly cancels the prime atom scale:
    ∏_j (√q_j/log p)^(e_j/n) = √(p^k)/log p.
Consequently the full positive-time prime sum is
    P(ρ) = C^(−n) Σ_{admissible e} M_e B^(−J(e)) A_{p,k}(ρ)
         = α Z(ρ),
    α=C^(−n) B^(−Jmax),
    Z(ρ)=Σ_{admissible e} B^(Jmax−J(e)) M_e A_{p,k}(ρ) ∈ O_K.
Here admissible means a hit on a prime-power atom, and p,k are determined by e. Each slot in this base-B algebraic integer packet is occupied by at most one e; no monomial collision occurs. In particular the pure e_j=n slot has coefficient exactly A_{p_j,k_j}. This includes the first exponent and all higher-degree local factors even where mixed terms coincide at the same prime power.

**Algebraic radix lemma.** For algebraic-integer digits in a fixed number field, radix-B encoding on a fixed finite length is injective whenever the house of each digit difference is <B. Indeed, equality of codes forces the constant digit difference to be B times an algebraic integer. A nonzero algebraic integer has house at least one (nonzero integer norm), and multiplying it by positive rational integer B multiplies its house by B. The strict digit bound forces zero, then division and induction. The Lean proof of this lemma is included. In our packet the conjugate bounds give difference house≤2hd n! = B−1. All pure digits are hence determined; use §§2–3 to recover ρ.

The norm supplies an explicit noise margin, not merely exact injectivity. Every conjugate of ΔZ = Z(ρ)−Z(ρ') has modulus bounded by H=B^(Jmax+1)−1 from the geometric series and digit bounds. For nonzero ΔZ, the integer norm gives |ΔZ|≥H^(−(r−1)) at the chosen embedding. Thus any two distinct records have prime-statistic separation at least
    σ=α H^(−(r−1)) > 0.
The dimension and conductor range can be large; precision is astronomically small in this conservative universal encoding. It reduces the number of physical measurements to one, not the total bit or computational cost. The ordinary two-exponent construction of v14 is a more economical special case.

## 5. Unconditional completed Artin spectral formula, including poles

Artin formalism and Brauer induction provide meromorphic continuation and functional equation. In this particular twist there is an especially useful pole control. If M/F is the kernel field of ρ and Eη/F the order-ℓ cyclic field of η, they are linearly disjoint over F because [M:F]≤D<ℓ. Consequently the finite Galois group of M Eη/F is Gal(M/F)×C_ℓ. Brauer induction of ρ from one-dimensional characters of subgroups of Gal(M/F), then tensored with η, expresses ρ⊗η as an integer linear combination of inductions of **nontrivial** one-dimensional characters Ψ×η of H×C_ℓ. The completed Artin L-function is accordingly a product and quotient of completed nonprincipal finite-order Hecke L-functions. Every such factor is entire with nonzero Euler product on Re s>1, its dual controls Re s<0, and the standard Hecke nonvanishing result on Re s=1 plus functional equation excludes boundary zeros. Thus the completed Artin signed divisor lies in 0<Re z<1; interior poles are permitted. In the regular representation corollary, the Artin function is itself one nonprincipal Hecke L-function, so no poles.

Write Φ(z)=∫hₙ(t)e^((z−1/2)t)dt. The classical Weil explicit formula gives, in this positive-support convention,
    Y∞ = −Σ_z ord_z Λ(s,ρ⊗η) Φ(z)
       = P(ρ) + Σ_{μ} ∫_0∞ [ e^(−(1/2+μ)t)/(1−e^(−2t)) ] hₙ(t) dt .
There are at most hd real gamma shifts μ∈{0,1}, using Γ_C(s)=Γ_R(s)Γ_R(s+1). The conductor term vanishes since hₙ(0)=0. For clarity one can derive the formula by integrating Λ'/Λ(s) times Φ(s) on a right line (Re s>1) and shifting to the reflected left line: the Euler logarithmic derivative and the gamma integral give the negative of the displayed positive-return terms, by Fourier inversion. The functional equation replaces the left-line terms by the dual at the right line with reflected test hₙ(-t), which is zero at every positive nonzero return and at zero. Residues count zeros with positive and poles with negative order; smooth compact support gives fast vertical decay. Equivalently apply the classical explicit formula to the nonprincipal Brauer Hecke factors and add with their signed coefficients, using Artin local induction and equality of completed factors. No unproved Artin holomorphy or GRH is used.

Since all centers≥log 2 and δ<log 2/4, the support has t≥(log 2)/2, on which the absolute gamma kernel is at most 2 per shift. Normalizing c_j/C to sum one gives ∥hₙ∥₁≤2δ (all expanded weights sum one). Thus |Y∞−αZ|≤4hdδ. Select δ also strictly below σ/(16hd); all constants defining σ are independent of δ and Kconv. Gamma bias is <σ/4 without requiring the archimedean type as prior input.

## 6. Explicit computable finite height, error tolerance and separation

The previous formula concerns the full signed divisor. To make it a finite observation, let Sη be the finite set of rational primes below the conductor of η. The field L=M Eη has degree over F at most Dℓ and is unramified off S∪Sη. Put N₀=hDℓ and D_L^*=Δ(F,S∪Sη,Dℓ). Every intermediate cyclic field occurring in the Brauer factors has degree ≤N₀ and absolute discriminant ≤D_L^*, by the tower discriminant identity. The zeros of a nonprincipal one-dimensional Hecke factor are among the zeros of the Dedekind zeta of its cyclic field over the intermediate base: abelian factorization has no interior poles to cancel them. The explicit zero count from Hasanalizade, Shen and Wong (2021) implies conservatively for T≥1
    N(T) ≤ J₀ T²,   J₀=2 log D_L^*+25N₀+5.
Indeed drop the negative main-term contribution −T n log(2πe)/π, bound log T≤T and T≥1 in their error 0.228(log d+n log T)+23.108n+4.520.

A uniform finite combinatorial constant b_D is computable: enumerate multiplication tables of groups of order ≤D, enumerate their ordinary irreducible characters and induced one-dimensional subgroup characters, and find integer Brauer decompositions by integer linear algebra (Brauer guarantees solvability). Take the maximum ℓ¹ coefficient sum of these decompositions, at least one. For ρ of complex dimension≤d, a Brauer decomposition then has ℓ¹ coefficient sum at most d b_D. As signed divisors add and cancellations cannot increase total variation, the total number of zeros plus poles of Λ(ρ⊗η) in |Im z|≤T, counted with absolute multiplicity, is bounded by J T², where J=d b_D J₀. This is an explicit finite algorithm for the constant, not a claim of an efficient closed formula for b_D.

Write L₀=log Q+δ. Differentiating one convolution factor at a time gives ∥hₙ^(n)∥₁≤∥f'∥₁^n≤2^n/Kconv. Integration by parts n times implies for any signed-divisor point with height y≠0
    |Φ(z)|≤A |y|^(−n),
    A=2^n e^(L₀/2)/Kconv ≤ 2^n e^(L₀/2)·2δ/(r₀/2)^n.
The strip bound suffices even for poles, no RH. Dyadic shells 2^jT<|y|≤2^(j+1)T, T≥1, yield
    |Y∞−Y_T| ≤ 4 J A T^(2−n)/(1−2^(2−n)).
In particular choose any T≥1 strictly larger than [32 J A/(σ(1−2^(2−n)))]^(1/(n−2)), using the explicit upper bound for A. Then truncation error<σ/8. Let ε=σ/8. The sum of gamma, truncation and measurement errors is strictly less than σ/2. Thus the observed value singles out the unique codeword among the finite possible algebraic-integer coefficient packets. Finite list of candidate digits can be enumerated using d eigenvalues from the finite E-th roots and zero padding, plus finite combinations of tags. If one needs an actual ρ rather than the equality criterion, finite Galois fields of bounded degree and discriminant can be enumerated effectively by classical Hermite/Minkowski algorithms, their character tables computed, and matched to the decoded prime traces.

**Quantitative signed-spectrum rigidity:** Distinct representations have truncated signed-statistic difference >σ/4 (two gamma errors <σ/2 plus two truncation errors <σ/4). Consequently their signed complex divisors through T cannot coincide. Even using ordinary zeros only, this applies to the twisted Hecke L-functions of distinct bounded Galois extensions. If their zero counts agree and a bijection pairs their zeros within distance λ, then since |Φ'|≤2δ L₀e^(L₀/2) on the strip, the stat difference is at most JT²·2δ L₀e^(L₀/2)λ. Every such matching between distinct extensions therefore has maximum displacement >σ/[8JT²δ L₀e^(L₀/2)]. For general signed divisors, apply the same bound to sign-preserving matchings; if sign-counts differ the signed divisors are already distinguished.

## 7. Reach beyond finite-image spectral data

The mixed-power algebraic packet mechanism itself does not need an L-function: for any finite marked Euler table with algebraic-integer unnormalized coefficients in a fixed number field and known conjugate bounds, it recovers all local factors from one positive-time return functional. For pure weight w, replace √q in c_j by q^((w+1)/2); the same-prime average gives exact scale cancellation. This includes the actual local H¹ Frobenius polynomials of arbitrary-dimensional abelian varieties over arbitrary number fields. In that purely arithmetic observation model, the v11 unconditional Tate-image comparison criterion gives isogeny determination (Faltings). To replace that prime-return functional with an actual global signed zero statistic for arbitrary abelian varieties would need the corresponding analytic continuation/functional equation or the full native geometric bridge; that broader analytic claim remains separate. For finite image, the meromorphic theorem above supplies this analyticity without assumptions and uses poles correctly.

## Sources and verification status

* Ahn–Kwon, explicit degree-one Chebotarev: https://www.numdam.org/item/AIF_2019__69_3_1411_0/ .
* Achter, discriminant and comparison bound: https://www.math.colostate.edu/~achter/math/isog.pdf .
* Grunwald–Wang finite-order tag prescription: Smit, https://arxiv.org/abs/1901.06894 (§2.1). Full twisted L-series determination is prior art, as are Artin induction and Chebotarev. The contribution here is finite homogeneous mixed-power packet coding and explicit positive-noise signed spectral recovery, not the classical theorems.
* Brauer meromorphic continuation, Artin formalism and class field theory: https://www.math.columbia.edu/~chaoli/docs/ClassFieldTheory.html ; https://www.math.iitb.ac.in/~dprasad/artin.pdf . Classical Hecke explicit formulas are used in the above integral proof. 
* Hasanalizade–Shen–Wong, *Counting zeros of Dedekind zeta functions*: https://arxiv.org/abs/2102.04663 .
* Algebraic integral norm margin and tag polynomial injection were previously formalized in NIGHTFALL v11, general mixed exponent collision and algebraic radix injection are new checked Lean lemmas. The complete unconditional analytic argument uses established classical results, and is written mathematics rather than a full newly mechanized proof of Brauer induction, class field theory and the explicit formula. There is no claim of an unconditionally stronger theorem than all other research programs. No global priority assertion; a targeted survey found the earlier full-L-series and ordinary Artin determination results, not a verified predecessor for the complete finite-noisy homogeneous mixed-power construction.

## Exact demonstration of mixed-power coding and verification
The companion benchmark enumerates all 126 unordered fourfold convolution tuples for q=2,4,8,3,9,27; ten hit genuine prime-power returns, including four genuinely mixed hits, and 116 are excluded. All 126 Kronecker exponents are distinct, each pure digit reproduces the exact trace, and the complete algebraic packets for the regular representations of Q(√5)/Q and Q(√13)/Q are different. At 3 the former is inert and the latter splits. This is an exact local arithmetic test, not numerical computation of the corresponding Hecke zeros.

Eight new Lean endpoints in four modules passed Lean 4.34.1 and independent kernel replay, with standard axioms only. The actual FDRep character API is used for conjugacy-representative recovery; a second checked theorem recovers the kernel of a finite quotient through its regular permutation fixed-point character. The algebraic digit proof and noisy packet theorem use Mathlib's ring of integers and number-field house, and reuse the v11 algebraic norm separation. Source, benchmark and replay receipts accompany this note. The triangle-free unit-distance subclass extension is kept as a separate appendix and is not claimed to improve the unrestricted edge floor.
