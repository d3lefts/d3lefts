# Unconditional finite noisy zero determination of rational elliptic curves
NIGHTFALL Research · Devin J. Wright · AI-assisted research · 1 January 2027

A classical arithmetic consequence of NIGHTFALL's homogeneous cyclic recovery machinery. This version removes the open geometric realization premise from the theorem itself. It does not claim to certify the full arithmetic tensor curve for arbitrary number fields.

## 1. Main theorem

Fix a positive integer M and a real a>0. Consider every elliptic curve E/Q whose conductor N_E divides M. There exist a single nonnegative smooth scalar profile f supported in (0,a), an even integer n≥4, a computable height T>0, and explicit ε>0 with the following property.

Let h=f^{*n}, F(t)=h(t)+h(-t), and let Φ(s)=∫_R F(t)exp((s−1)t)dt. Count zeros ρ of the completed elliptic curve L-function with multiplicity, including off-critical-line zeros. One real number
    Y_T(E) = −(1/2) Σ_{|Im ρ|≤T} Φ(ρ) − ∫_0^∞ h(t)/(e^t−1)dt
determines the Q-isogeny class of E, even if the measured value has absolute error ≤ ε. No Riemann hypothesis, generalized Riemann hypothesis, unproved modularity, Langlands or arithmetic tensor curve premise enters this result. The use of the classical modularity theorem, Sturm's theorem, Weil's explicit formula, and Faltings' theorem is explicit.

In particular, all nonisogenous curves in this family have quantitatively separated finite complex-zero multisets (§5). The observation consumes a finite weighted sum over actual complex zeros, not just their ordinates. It is not an assertion that the relevant zeros have already been enumerated or that this is computationally faster than determining Fourier coefficients directly.

For any conductor bound Q, take M=lcm(1,...,Q) to cover conductors ≤Q without needing the exact conductor in advance.

### 2. Finite arithmetic comparison and the single scalar code

Let B=max(2, floor([SL₂(Z):Γ₀(M)]/6)); the index is M∏_{p|M}(1+1/p). The modularity theorem associates E with a normalized weight-2 rational cusp newform of level N_E. By inclusion it lies in S₂(Γ₀(M)). Sturm implies equality of forms when Fourier coefficients through B coincide.

For each rational prime p≤B, let α_p,β_p be the roots of its reciprocal Euler factor, zero-padded for bad reduction. Both α_p+β_p and α_pβ_p are integers, |α_p|,|β_p|≤√p. Include p in the sampling set, and include p² if p²≤B. If q=p^k is sampled, k=1 or 2, put d_q=α_p^k+β_p^k ∈Z. Recovering d_p recovers a_p; recovering d_{p²} recovers the determinant α_pβ_p=(d_p²−d_{p²})/2. Recover all a_{p^j} with p^j≤B using a_{p⁰}=1, a_p=d_p and a_{p^j}=a_p a_{p^{j−1}}−(α_pβ_p)a_{p^{j−2}}. For p²>B only a_p is needed; multiplicativity recovers every Fourier coefficient through B. This works even when two conductors differ and allows multiplicative or additive reduction. Hence the recovered digits determine the form by Sturm, and the isogeny class by Faltings (or modularity plus Eichler–Shimura correspondence).

Enumerate these m distinct prime powers q_j=p_j^{k_j} in any fixed order. Set U_j=floor(2√q_j), b_j=2U_j+1, P_j=∏_{i<j}b_i, r_j=q_j/log p_j, C=Σ_j r_j P_j, w_j=r_j P_j/C. All w_j>0 and Σw_j=1. Then d_q∈[-U_q,U_q]. Define Z_E=Σ_j P_j d_{q_j}. This is an integer and is injective on the entire signed-digit box: adding the known offset ΣP_j U_j converts it to the ordinary mixed-radix expansion. A highest differing digit cannot be canceled by all lower differing digits; equivalently apply Euclidean division successively. Distinct codes give separation ≥1/C after scaling by C.

Optional precision optimization: order by decreasing r_j/(b_j−1). For two adjacent offers i,j, placing i first costs r_i+b_i r_j, versus r_j+b_j r_i. The stated order weakly minimizes this quantity; the common prior multiplier and the suffix's multiplier are unchanged upon a swap. Repeated inversion swaps therefore prove globally optimal order among these fixed mixed radices. The optimal precision on actual isogeny classes may be better still.

### 3. One homogeneous short profile, exact prime-power isolation

Choose an even n≥4 satisfying log B<na. Choose δ>0 below min(log2/4, na−log B, 1/[2n(B+1)^n]). Set r=δ/n. Take the specific smooth even bump
    b(t)=exp(1−1/(1−(t/r)²)) for |t|<r, and 0 otherwise.
It is nonnegative, peaked at 1, monotone on each half, so ∥b'∥₁=2. On [−r/2,r/2], b≥exp(−1/3)>1/2, so ∫b≥r/2. Let K=b^{*n}(0)>0 and κ=b^{*n}/K. Because n is even, b^{*n} is the autocorrelation of b^{*(n/2)}: Cauchy–Schwarz implies 0≤κ≤1 and κ(0)=1. It has support [−δ,δ], and ∫κ≤2δ. Moreover K≥(r/2)^n/(2δ) from (∫b)^n=∫b^{*n}≤2δK.

Define
    f(t)=K^{−1/n} Σ_j w_j^{1/n} b(t−log(q_j)/n).
This has support strictly in (0,a). Put h=f^{*n}. Its expanded positive terms have centers log A/n, where A=∏_{r=1}^n q_{j_r}≤B^n, and amplitude ∏w_{j_r}^{1/n} times translated κ.

If a center equals any prime-power return log(p^k), then ∏ q_{j_r}=p^{kn}. By unique factorization all underlying primes equal p. Each selected exponent is 1 or 2. Their sum is kn; their average k is an integer in [1,2], forcing all exponents equal k. Thus every collision with a genuine prime-power return is a homogeneous tuple, and the associated q_j=p^k is the unique sampled entry. For any noncollision log(A)/n ≠ log(p^k), positivity and integrality give separation at least 1/[n(A+1)]≥1/[n(B^n+1)] (compare A to its consecutive integer; for p^{kn}<A use log A−log(A−1)≥1/A). The chosen δ is smaller. Consequently h(log q_j)=w_j and h(log p^k)=0 for every nonsampled prime power. No need to require disjoint mixed pulses. This extends v13's first-prime-powers-only packing to the additional second powers needed for unknown local determinant and bad reduction.

We have ∥h∥₁≤2δ(Σ_j w_j^{1/n})^n≤2δ m^{n−1}; differentiation of each convolution factor once gives ∥h^{(n)}∥₁≤∥f'∥₁^n≤2^n m^{n−1}/K. Thus for F=h+h reflected, ∥F∥₁≤4δm^{n−1}, ∥F^{(n)}∥₁≤2^(n+1)m^{n−1}/K. Its support is in [−L,L], L=log B+δ, and F vanishes around zero.

### 4. Classical unconditional explicit formula and a computable finite cutoff

Use the elliptic curve normalization Λ_E(s)=(√N_E/(2π))^s Γ(s)L(E,s), center 1. Modularity gives the entire continuation, functional equation Λ_E(s)=ε_EΛ_E(2−s), exponential bounds and Euler product required by the Guinand–Weil formula. Write it in the real even compact test convention of Mestre (1986) and Watkins et al. (§7). The Fourier transform at complex ordinate (ρ−1)/i is Φ(ρ). Since F(0)=0, the conductor term and origin subtraction vanish. The archimedean term is the same for every elliptic curve over Q. The identity is
    Σ_ρ Φ(ρ) = −2 ∫_0^∞ h(t)/(e^t−1)dt
                 −2 Σ_{p,k≥1} (α_p^k+β_p^k)(log p)/p^k · h(log p^k).
It sums over all zeros of the completed function, with multiplicities, without restricting to the critical line. The even real test and conjugation invariance make the sum real. No positivity assumption or GRH is used. By §3 the calibrated full spectral statistic Y∞ equals exactly Σ w_j(log p_j/q_j)d_{q_j}=Z_E/C. Unlike v13, the common gamma term is removed exactly; it does not consume a noise budget.

For completeness here is a fully explicit, conservative uniform zero count and truncation bound. Let λ=2π/√M, G=(1+e^{−λ})/(1−e^{−λ})³. The modular form coefficients satisfy |a_k|≤d(k)√k≤k², as follows from the local root bounds. For t≥1, the modular cusp form g_E satisfies
    |g_E(it/√N_E)|≤Σ_{k≥1} k² e^{−λ k t}≤G e^{−λ t}.
The Mellin expression, split at 1 using the modular transformation, is
    Λ_E(s)=∫_1^∞ g_E(it/√N_E) (t^s+ε_E t^{2−s}) dt/t.
On |s−2|≤R, integer R≥1, both powers have magnitude≤t^(R+2). Consequently
    max|Λ_E(s)|≤2G Γ(R+2)/λ^(R+2).
At s=2, every Euler root gives |1−α_p/p²|≤1+p^(−3/2); log(1+u)≤u and Σ_{k≥2}k^(−3/2)≤2 yield |L(E,2)|≥e^(−4). Therefore |Λ_E(2)|≥e^(−4)/(4π²), uniformly.

Every zero lies in 1/2≤Reρ≤3/2, by the Euler product at the right and functional equation at the left. For T≥1 choose radius R=2ceil(T+2), so every zero with |Imρ|≤T is within R/2 of 2. Jensen's inequality gives the count N_E(T)≤log(max|Λ|/|Λ(2)|)/log2. Since R+2≤4(T+2), Γ(R+2)=(R+1)! and log Γ(R+2)≤(R+2)log(R+2)≤16(T+2)², this implies
    N_E(T)≤ J(T+2)²,
    J=[log(8π²G)+4+16+4max(0,log(1/λ))]/log 2.
The estimate is deliberately coarse, uses no hypothesis about zero locations beyond the unconditional strip, and is completely explicit.

By integrating by parts n times,
    |Φ(ρ)|≤ A |Imρ|^(−n),
    A=2^(n+1) e^(L/2) m^(n−1)/K.
A computable upper bound is obtained by replacing K by (r/2)^n/(2δ). For T≥2, use dyadic shells 2^jT<|Imρ|≤2^(j+1)T and (2^(j+1)T+2)²≤16·4^j T². Summation gives
    |Y∞−Y_T|≤8 JA T^(2−n)/(1−2^(2−n)).
The formula is absolutely convergent. Take any T≥2 strictly larger than
    [64 C J A/(1−2^(2−n))]^(1/(n−2)).
Then truncation contributes less than 1/(8C). Measurement error ε=1/(4C) still leaves total error <3/(8C)<1/(2C). Rounding C times the measured real statistic yields Z_E, and §2 completes the proof. All constants are computable from M and a, independent of the curve; no need to calculate actual zeros to prove this theorem. A finite cutoff means that the observer's statistic depends only on the complex zeros with heights ≤T, not that a computation of those zeros has been carried out.

### 5. Unconditional finite zero multiset separation

For two nonisogenous curves E,E' as above, exact full calibrated codes differ by at least 1/C. Each truncation error is less than 1/(8C), so |Y_T(E)−Y_T(E')|>3/(4C). In particular their finite complex-zero multisets through T differ (with multiplicity). If counts differ, that is already a distinction. Otherwise consider any bijection of the two lists, with largest displacement η. Because the strip is convex, along the straight segment between matched zeros
    |Φ'(s)|≤L e^(L/2)∥F∥₁≤4L e^(L/2) δ m^(n−1).
The difference of the calibrated sums (gamma cancels) is therefore at most
    2 J(T+2)² L e^(L/2) δ m^(n−1) η.
Combining proves a strictly positive uniform lower bound on every such matching distance:
    η > 3/[8 C J(T+2)² L e^(L/2) δ m^(n−1)].
This is an explicit downstream conclusion about actual L-function zeros, not just a conditional observation on the arithmetic tensor curve. It is conservative; optimal cutoff and noise tolerance are open. It does not assert that any zero lies on a particular line, or bounds analytic rank by an unproved conjecture.

### 6. Exact finite example
For M=37, B=6. The sampled powers are 2,4,3,5 in the optimal radix order, digits bounded by 2,4,3,4, radices 5,9,7,9 and place weights 1,5,45,315. A 160-bit FLINT/Arb check gives C≈1133.224108425568845 and 1/(2C)≈0.0004412189930. Counting finite-field points directly on E37a1: y²+y=x³−x and E37b1: y²+y=x³+x²−23x−50 gives code vectors (−2,0,−3,−2) and (0,−4,1,0), integer codes −767 and 25 and distinct calibrated spectral centers −0.6768299353 and 0.02206094965. The exact rational-count calculation is not an actual evaluation of the zero sums. The conductors are independently recorded in the LMFDB. For a=1/10 and n=18, exhaustive 1,330 unordered mixed products gives smallest noncollision clearance >0.000197, so δ=1/10000 works, much larger than the general uniform bound. The audit verifies the explicit zero cutoff T=30,000,000 and the tail inequality in ball arithmetic. It is not a practical optimized zero-search method.

## Sources and priority
* Modularity: Breuil, Conrad, Diamond, Taylor, *On the modularity of elliptic curves over Q: wild 3-adic exercises*, JAMS 14 (2001), https://doi.org/10.1090/S0894-0347-01-00370-8. For statements and normalization see https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec24.pdf.
* Sturm, finite Fourier comparison: Stein's computational modular forms text, https://wstein.org/books/modform/modform/newforms.html (Theorem 9.18 and Corollary 9.20).
* Mestre, https://www.numdam.org/item/CM_1986__58_2_209_0/ (1986), classical explicit formula; Watkins et al., https://magma.maths.usyd.edu.au/~watkins/papers/RANK7.pdf (formula and normalization, §7).
* Faltings' isogeny theorem yields equality of isogeny classes from the same L-series; see https://jmilne.org/math/Books/EC2.pdf.
* Example records https://www.lmfdb.org/EllipticCurve/Q/37/a/1 and https://www.lmfdb.org/EllipticCurve/Q/37/b/2.

Classical ingredients are established prior results. What is contributed here is their explicit combination into one noise-tolerant arbitrary-short homogeneous profile, prime/prime-square packing, an exact mixed-radix pricing, a uniform finite zero-height cutoff and finite complex-zero separation. A focused literature search located the classical full-L-series determination and explicit formula literature, but no direct exact predecessor for this specific combined statement; global uniqueness is unestablished. The new arithmetic/combinatorial Lean lemmas do not formalize the classical modularity, Sturm, Faltings, analytic continuation, or explicit formula from first principles. The unconditional mathematical proof uses these as theorems already proved in the literature. The geometric v13 result over arbitrary number fields remains separately dependent on the upstream arithmetic tensor curve realization. This proof is not conditional on that construction.
