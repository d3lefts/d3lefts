---
title: "Finite-support complex sequential growth: extension and the antichain limit"
subtitle: "NIGHTFALL | Author-side theorem note v1.1"
author: "Devin J. Wright — Independent researcher"
date: "28 November 2026"
geometry: margin=1in
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,amsthm}
  - \allowdisplaybreaks[2]
---

**Review status.** Complete author-side proofs, exact finite checks and a targeted prior-art comparison. Not independently refereed, Lean-certified, or globally priority-cleared. Private research draft; not a submission.

# Abstract

For scalar complex sequential growth of naturally labelled causal sets, let $t_0=1$, let $r$ be the largest index of a nonzero coupling, and assume that all transition denominators are nonzero. We prove that the cylinder amplitudes extend to a countably additive complex measure precisely when $r=0$, or $r=1$ with positive real $t_1$, or $r\ge2$. The last case removes the separation condition on the two largest nonzero indices in Surya and Zalel's finite-support sufficient criterion. The argument controls the absolute-amplitude excess using the inverse sizes of actual ancestral sets, rather than the worst configuration at each stage. All positive moments of the accumulated absolute weight are bounded. In the extendible cases the full-prefix induced-order limit is the antichain, in the sense of almost-sure vanishing comparable-pair density under total variation. An explicitly signed model outside the earlier summability criterion admits an exact series for its total variation. These statements concern fixed finite support and scalar complex measures, not general quantum dynamics or every continuum-limit prescription.

# 1. Model and main statements

Let $C_n$ be the naturally labelled order on $[n]=\{1,\dots,n\}$ obtained by successive births of maximal elements. A birth chooses a down-set $P\subseteq C_n$ as its strict past. Put $p=|P|$, $m=|\max P|$, and
$$
N_j(P)=\binom{p-m}{j-m},\qquad
f_n=\sum_{j=0}^{r}\binom nj t_j,\qquad
A(C_n,P)=\frac{\sum_{j=0}^{r}t_j N_j(P)}{f_n}.
$$
Binomial coefficients outside their range are zero. Assume $t_0=1$, $r=\max\{j:t_j\ne0\}<\infty$, and $f_n\ne0$ for all $n\ge0$. This is the scalar complex version of the Rideout--Sorkin growth rule [1,2]. Each $j$-subset has a unique down-closure $P$; exactly $N_j(P)$ such subsets generate $P$, since they must include all maximal elements of $P$. Thus $\sum_P N_j(P)=\binom nj$, and $\sum_P A(C_n,P)=1$.

Let $a_n(C)$ be the product of the transition amplitudes on the unique labelled history ending at $C$. The cylinder amplitudes are consistent and sum to one. Let $S_n=\sum_{C_n}|a_n(C_n)|$. On the same labelled history space $\Omega$, define the auxiliary probability law $Q$ using row-normalized absolute transitions:
$$
q(C,P)=\frac{|A(C,P)|}{\sum_D|A(C,D)|},\quad
\zeta(C)=\sum_P|A(C,P)|-1,\quad
W_n=\prod_{i=0}^{n-1}(1+\zeta(C_i)).
$$
Then $W_n\ge1$ increases along histories and $|a_n(C)|=Q(C)W_n(C)$. Here $Q(C)$ denotes the probability of the corresponding cylinder, not a physical probability postulate.

**Theorem 1 (extension classification).** The cylinder measure extends to a finite countably additive complex measure $\mu$ on the cylinder-generated $\sigma$-algebra if and only if
$$
r=0,\quad\text{or}\quad r=1\text{ with }t_1\in(0,\infty),\quad\text{or}\quad r\ge2.
$$
For $r\ge2$, for every $\theta>0$ and $0<\gamma<1/16$,
$$
\sup_n\mathbb E_Q W_n^\theta<\infty,\qquad
\mathbb E_Q(W_\infty^\theta-W_n^\theta)=O_{t,\theta,\gamma}(n^{-\gamma}).
$$
Moreover $\mu=hQ$ for a complex density $h$, $|h|=W_\infty\ge1$ almost surely. In particular $|\mu|=W_\infty Q$ and $S_\infty=\|\mu\|_{\rm TV}$.

**Theorem 2 (geometry).** In all extendible cases, let $Y_n$ be the fraction of unordered comparable pairs of $C_n$ for $n\ge2$. For $r\ge2$,
$$
\mathbb E_Q Y_n=O_t(n^{-1/r}),\qquad
\sum_C |a_n(C)|Y_n(C)=O_{t,\varepsilon}(n^{-1/r+\varepsilon})
$$
for every $\varepsilon>0$. For $r=1$, both expectations are $O_t(\log n/n)$; for $r=0$ they vanish. In every extendible case $Y_n\to0$ $|\mu|$-almost everywhere. Consequently every fixed non-antichain induced pattern has vanishing variation-weighted density. These bounds refer to prefixes in the specified growth model, not arbitrary exhaustions of a countable poset.

# 2. A geometry-dependent row bound

For $r\ge2$, divide the couplings by $t_r$, writing $\alpha_j=t_j/t_r$, $\alpha_r=1$, $F_n=f_n/t_r$. The amplitudes are unchanged. Define $a(P)=\sum_j\alpha_j N_j(P)$ and $Z(C)=\sum_P|a(P)|$. For sufficiently large $n$,
$$
F_n=\binom nr+O_t(n^{r-1}),\qquad |F_n|\ge c_t n^r,
\qquad Z(C)\ge|F_n|,
$$
and $q(C,P)=|a(P)|/Z(C)$. For an old vertex $v$, let $d(v)=|\downarrow v|$, including $v$; this is fixed at its birth.

**Lemma 3.** Uniformly in $C_n$ for all sufficiently large $n$,
$$
0\le\zeta(C_n)\le\frac{K_t}{n^2}\left(1+\sum_{v\le n}\frac1{d(v)}\right). \tag{1}
$$

**Proof.** Let $g(z)=|z|-\Re z$. Then $g(z+w)\le g(z)+2|w|$, and $Z(C)-|F_n|\le\sum_P g(a(P))$. Write $a(P)=U+bV+w$, with $U=N_r(P)$, $V=N_{r-1}(P)$, $b=\alpha_{r-1}$. The contribution $2\sum_P|w|$ is at most $2\sum_{j\le r-2}|\alpha_j|\binom nj=O_t(n^{r-2})$.

For a constant $K_0$ depending only on $r,b$,
$$
g(U+bV)\le K_0\frac{V}{1+p}. \tag{2}
$$
If $V=0$ this is immediate. If $V>0$ and $p\ge r$, then $U/V=(p-r+1)/(r-m)$. For large $p$ this is at least $2|b|$, so $\Re(U+bV)\ge U/2$, and rationalizing the difference gives
$$
g(U+bV)=\frac{(\Im b)^2V^2}{|U+bV|+\Re(U+bV)}\le\frac{2|b|^2V^2}{U}.
$$
The desired bound follows from the ratio formula. For the remaining bounded $p$, use $g(U+bV)\le2|b|V$ and increase $K_0$. For instance $B\ge\max(1,|b|)$, $p_*=r+2rB$, $K_0=\max(4B^2r,2B(p_*+1))$ suffice.

Since $r-1\ge1$, $\sum_P V/(1+p)$ sums $1/(1+|\downarrow T|)$ over all $(r-1)$-subsets $T$. Each $\downarrow T$ contains $\downarrow v$ for every $v\in T$. Averaging and then counting subsets containing each vertex yields
$$
\sum_P\frac{V}{1+p}\le\frac{\binom{n-1}{r-2}}{r-1}\sum_{v\le n}\frac1{d(v)}.
$$
Combining these estimates and dividing by $|F_n|$ proves (1). $\square$

In particular $\zeta(C_n)\le K'_t/n$. The improvement in (1) is that large pasts suppress the phase-dependent defect. It makes no assumption that the worst-case row excess is summable.

# 3. Rare-history moment control

**Lemma 4.** For every $q_0>0$ and $\epsilon>0$, $\mathbb E_Q W_N^{q_0}\le C_{t,q_0,\epsilon} N^\epsilon$ for $N\ge1$.

**Proof.** Put $L_k(n)=\#\{v\le n:d(v)\le k\}$ and $L_0(n)=0$. Let $\mathcal F_n$ be the natural history filtration. Every generating subset of a precursor of size at most $k-1$ lies among the $L_{k-1}(n)$ vertices with past size at most $k-1$. By the triangle inequality and the subset count,
$$
Q(d(n+1)\le k\mid\mathcal F_n)
\le \frac{\sum_j|\alpha_j|\binom{L_{k-1}(n)}j}{Z(C_n)}
\le K_1\frac{1+L_{k-1}(n)}n. \tag{3}
$$
Indeed, the numerator is $O_t((1+L_{k-1})^r)$, $Z\ge c_t n^r$ and $(1+L_{k-1})/n\le2$. Fix $n_0\ge2$ large enough for (1) and (3).

Write $I_{j,k}=1_{\{d(j)\le k\}}$, $H_k(N)=\sum_{j=n_0+1}^N I_{j,k}/j$, and $B_k(N)=\sum_{n=n_0}^N L_k(n)/n^2$. Interchanging finite sums and using $\sum_{n\ge j}n^{-2}\le2/j$ gives
$$
B_k(N)\le C(n_0)+2H_k(N). \tag{4}
$$
For any $\theta>0$, (3) implies, with a constant $C_\theta$ depending also on $t$,
$$
\mathbb E_Q\!\left[e^{2\theta I_{n+1,k}/(n+1)}\mid\mathcal F_n\right]
\le \exp\!\left(C_\theta\frac{1+L_{k-1}(n)}{n^2}\right).
$$
The process
$$
M_N=\exp\!\left(2\theta H_k(N)-C_\theta\sum_{n=n_0}^{N-1}\frac{1+L_{k-1}(n)}{n^2}\right)
$$
is a nonnegative supermartingale starting at one. Factoring $e^{\theta H_k}$ and applying Cauchy--Schwarz gives
$$
\mathbb E_Q e^{\theta H_k(N)}\le
\left[\mathbb E_Q\exp\!\left(C_\theta\sum_{n=n_0}^{N-1}\frac{1+L_{k-1}(n)}{n^2}\right)\right]^{1/2}.
$$
Induction on $k$, with $B_0=0$ and (4), proves $\sup_N\mathbb E_Q e^{\theta B_k(N)}<\infty$ for every fixed $k,\theta>0$. This controls rare histories without independence of the shallow-layer indicators.

Finally $1/d(v)\le1/k+I_{v,k}$. Applying (1) and $\log(1+x)\le x$,
$$
\log W_N\le C_0+(K_t/k)\log N+K_t B_k(N).
$$
The finite initial levels contribute a uniform finite constant. Choose $k$ so that $q_0K_t/k\le\epsilon$ and use the exponential-moment bound. $\square$

# 4. Polynomial decay of inverse past size

**Lemma 5.** For $r\ge2$, $\mathbb E_Q[1/d(j)]=O_t(j^{-1/16})$.

**Proof.** Compare the actual absolute row $q(P)$ to $p(P)=N_r(P)/\binom nr$, the law of the down-closure of a uniform $r$-subset of the current order. Uniformly over $C_n$,
$$
\sum_P\big||a(P)|-N_r(P)\big|\le\sum_{j<r}|\alpha_j|\binom nj=O_t(n^{r-1}).
$$
For nonnegative vectors $x,y$ of positive totals $X,Y$, $\sum_i|x_i/X-y_i/Y|\le2\sum_i|x_i-y_i|/Y$. Thus $d_{\rm TV}(q,p)\le K_3/n$. At each birth $j\ge r+1$, sample an ordered uniform $r$-subset $D_j$ of $[j-1]$, independently of the entire joint past, and maximally couple its down-closure in the actual order to the actual precursor with law $q$. Mark birth $j$ as flagged if the two precursors differ. Conditional on the joint past the flag probability is at most $K_3/(j-1)$ (enlarge $K_3$ for finite early stages). The two first entries of $D_j$ are distinct uniform parent labels. This coupling can be implemented by first drawing $D_j$ and then sampling from the conditional distribution in a maximal coupling of the two precursor laws.

For large $j$, set $m=\lfloor\sqrt j\rfloor\ge r+1$ and $h=\lfloor(\log j)/10\rfloor$. Explore the binary tree of first-two base parents from $j$ to depth $h$, stopping branches at labels $\le m$. Three bad events suffice: hitting a low label; a repeated label; a flagged internal vertex.

*Low labels.* On a fixed length-$h$ word in the two parent indices, before absorption the parent $U$ at vertex $v$ is uniform on $[v-1]$, since the labels decrease and its draw has not been exposed on that path. The bound $\mathbb E\sqrt{v/U}\le2\sqrt{v/(v-1)}\le3$ follows by summing $u^{-1/2}$. Absorb at the first low label with subsequent ratios one. Iterating gives $\mathbb E\sqrt{j/V_h}\le3^h$. Markov's inequality and a union bound over the $2^h$ words give probability at most $6^h j^{-1/4}$ of hitting a low label.

*Repeated labels.* Explore only until the first low label or repetition. At each distinct newly exposed internal label, the ordered parent pair remains uniform without replacement given the exposed base draws; the choice of the label uses only other draws. At most $2^{h+1}$ labels have been seen, and the parent population is at least $m$. A union bound over fewer than $2^h$ expansions gives $O(4^h/m)$.

*Flags.* For a label $v>m$, reachability from $j$ by a base-parent path of length less than $h$ is a function of the independent draws at labels strictly larger than $v$; it is independent of the joint history through $v$, hence of its flag. Do not condition on actual causal ancestry. The set of such reachable labels has at most $2^h$ elements (including $j$). Sum the probabilities of being reachable and flagged to obtain $O(2^h/m)$. This bound uses the unrestricted base reachability event, which contains the corresponding stopped-exploration event.

Off the three bad events, all binary-tree nodes are distinct and each internal node's two base parents belong to its actual past. All the nodes therefore belong to $\downarrow j$ by transitivity, so $d(j)\ge2^h$. Consequently
$$
\mathbb E_Q[1/d(j)]\le 2^{-h}+6^h j^{-1/4}+O(4^h/m+2^h/m).
$$
The decay exponents are at least $1/16$: $\log 2/10>1/16$, $1/4-\log 6/10>1/16$, $1/2-2\log 2/10>1/16$ and $1/2-\log 2/10>1/16$. Floors change only constants. This proves the lemma. $\square$

This coarse binary exploration is self-contained and works for the perturbed absolute law, rather than relying on inverse-moment estimates for an unperturbed recursive DAG. Stronger ancestry asymptotics in classical random recursive DAGs are known [7,8].

# 5. Proof of the extension classification

Put $\delta=1/16$. By Lemmas 3 and 5,
$$
\mathbb E_Q\zeta(C_n)=O_t(n^{-1-\delta}),\qquad
\mathbb E_Q\zeta(C_n)^2=O_t(n^{-2-\delta}),
$$
where the second estimate uses the uniform $O_t(1/n)$ bound. For fixed $\theta>0$, $W_{n+1}=W_n(1+\zeta(C_n))$ and $(1+\zeta)^\theta-1\le C_\theta\zeta$ for large $n$. Cauchy--Schwarz and Lemma 4 (with $q_0=2\theta,\epsilon=\delta/2$) give
$$
\begin{aligned}
0&\le\mathbb E_Q(W_{n+1}^\theta-W_n^\theta)\\
&\le C_\theta\mathbb E_Q[W_n^\theta\zeta(C_n)]\\
&\le C_\theta(\mathbb E_Q W_n^{2\theta})^{1/2}(\mathbb E_Q\zeta(C_n)^2)^{1/2}\\
&=O(n^{-1-\delta/4}).
\end{aligned}
$$
Summation proves uniform bounds for every positive moment. Monotone convergence identifies the moments of $W_\infty$. Now for any $b>1$, $\mathbb E_Q\zeta^b=O(n^{-b-\delta})$ by the same uniform row bound. Hölder with conjugate exponents $b,b/(b-1)$, using the uniform moment bound already established, improves the increment to $O(n^{-1-\delta/b})$. Summation yields the asserted rate for every $0<\gamma<\delta$.

On a positive-$Q$ $n$-cylinder set $h_n=a_n(C)/Q(C)$; define it to be zero on the remaining cylinders. Since cylinder amplitudes are consistent, $(h_n)$ is a complex $Q$-martingale with $|h_n|=W_n$ almost surely. Uniform second moments imply convergence almost surely and in $L^2(Q)$ to $h$. For each cylinder $E$, $\mathbb E_Q[h1_E]$ is its prescribed amplitude. Thus $\mu(E)=\int_E h\,dQ$ is a finite countably additive extension, unique because cylinders generate the $\sigma$-algebra. Its total variation is $|\mu|=|h|Q=W_\infty Q$, equivalent to $Q$. In particular $\|\mu\|_{\rm TV}=\mathbb E_Q W_\infty=\lim_n S_n$. The rank-one decoherence functional $D(E,F)=\mu(E)\overline{\mu(F)}$ is well-defined and strongly positive; the proof does not cover higher-rank decoherence functionals.

For $r=0$ only the empty precursor occurs, so the measure is a point mass. For $r=1$, the only nonzero numerators are $1$ on the empty precursor and $t_1$ on each of the $n$ principal ideals. Hence each row has absolute sum
$$
\frac{1+n|t_1|}{|1+nt_1|}=1+\frac{1-\cos(\arg t_1)}{n|t_1|}+O_t(n^{-2}).
$$
If $t_1>0$ is real, the rows are probabilities and $S_n=1$. Otherwise the product of row absolute sums diverges; a finite complex measure would bound all $S_n$ by its variation, an impossibility. This part agrees with [2], with the phase factor made explicit. Theorem 1 follows. $\square$

# 6. Proof of the antichain limit

For $r\ge1$, use $\alpha_j=t_j/t_r$, $F_n=f_n/t_r$, and $Z(C)=\sum_P|\sum_j\alpha_jN_j(P)|$ as above (also for $r=1$). Fix a vertex $i$. Let $U_i(n)$ be its inclusive up-set at stage $n\ge i$. A precursor creates a descendant of $i$ exactly when its generating subset intersects $U_i(n)$, by upward closure. Counting subsets with at least one vertex in $U_i(n)$ and using the triangle inequality gives
$$
Q(n+1\in U_i(n+1)\mid\mathcal F_n)
\le |U_i(n)|\frac{\sum_{j=1}^r|\alpha_j|\binom{n-1}{j-1}}{Z(C_n)}.
$$
The leading numerator is $\binom{n-1}{r-1}=r\binom nr/n$; the remaining terms are $O_t(n^{r-2})$ (zero if $r=1$). The denominator is at least $|F_n|=\binom nr+O_t(n^{r-1})$. Thus the last factor is at most $r/n+O_t(n^{-2})$ for all sufficiently large $n$, uniformly over histories. Iteration from $|U_i(i)|=1$, absorbing the finite initial stages into the constant, gives
$$
\mathbb E_Q|U_i(n)|\le \min\{n,C_t(n/i)^r\}.
$$
The comparable-pair count is $\sum_i(|U_i(n)|-1)$. For $r>1$, split the sum at $L=\lceil n^{1-1/r}\rceil$; the first part is at most $nL$, the second at most $C_t n^r\sum_{i>L}i^{-r}=O_t(n^{2-1/r})$. For $r=1$ the sum is $O_t(n\log n)$. This proves the expectation bound. Along powers of two, Markov's inequality and Borel--Cantelli imply $Y_{2^k}\to0$ almost surely. The comparable-pair count increases with $n$, so comparison between consecutive powers of two gives $Y_n\to0$ for all $n$. By Theorem 1, $|\mu|$ and $Q$ are equivalent (trivially so in the real cases), giving the asserted almost-sure statement.

For $r\ge2$, use Hölder with any exponent $a>1$, its conjugate $a'=a/(a-1)$ and $Y_n^{a'}\le Y_n$:
$$
\sum_C |a_n(C)|Y_n(C)=\mathbb E_Q W_nY_n
\le(\mathbb E_Q W_n^a)^{1/a}(\mathbb E_Q Y_n)^{1/a'}.
$$
Taking $a$ sufficiently large gives the rate of Theorem 2. For $r=1$ in the extendible case $W_n=1$. For any fixed $k$-vertex pattern other than the antichain, its induced density is at most $\binom k2 Y_n$ by the union bound on sampled pairs. In particular the complex-amplitude mean of every non-antichain pattern density tends to zero, and that of the antichain density tends to one, by normalization. The induced-order pattern limit is therefore the antichain. In particular a finite Lorentzian diamond of positive interior volume, with its normalized spacetime volume, has positive comparable-pair density and is excluded. $\square$

# 7. Exact signed example beyond the earlier criterion

Take $(t_0,t_1,t_2)=(1,-1/2,1)$, all higher couplings zero. Then $f_n=((n-1)^2+1)/2>0$. The only negative numerator is $-1/2$ for a singleton precursor, corresponding to a minimal vertex. If $M_n$ counts minimal vertices, the exact row defect is $M_n/f_n$. On the $n$-antichain this is $n/f_n\sim2/n$, and on the chain (for $n\ge1$) it is $1/f_n$. Thus the worst-case sufficient test diverges while the chain necessary obstruction does not apply. Theorem 1 establishes extendibility nonetheless.

Let $b_n(m)$ sum the absolute weights of histories with $M_n=m$, starting with $b_0(0)=1$. The empty precursor increases $m$ by one and has absolute transition amplitude $1/f_n$; the other precursors preserve $m$. Consequently
$$
b_{n+1}(m)=\left(1+\frac{m-1}{f_n}\right)b_n(m)+\frac{b_n(m-1)}{f_n}.
$$
Put $P_n(z)=\sum_m b_n(m)z^m$. Then $P_{n+1}=(I+L/f_n)P_n$, with $L=z\partial_z+z-1$. Since $L=e^{-z}(z\partial_z-1)e^z$, acting on $P_0=1$ gives the exact finite identity
$$
S_n=P_n(1)=e^{-1}\sum_{j=0}^\infty\frac1{j!}\prod_{k=0}^{n-1}\left(1+\frac{j-1}{f_k}\right).
$$
For $n\ge1$ the $j=0$ term is zero and the other terms are nonnegative and increasing in $n$. The standard Euler product for $\sinh$ gives, for $j\ge1$,
$$
\begin{aligned}
\prod_{k=0}^\infty\left(1+\frac{j-1}{f_k}\right)
&=j(2j-1)\prod_{\ell=1}^\infty\frac{\ell^2+2j-1}{\ell^2+1}\\
&=\frac{j\sqrt{2j-1}\sinh(\pi\sqrt{2j-1})}{\sinh\pi}.
\end{aligned}
$$
Monotone convergence gives the finite limit
$$
\boxed{S_\infty=\frac1{e\sinh\pi}\sum_{j=1}^\infty
\frac{j\sqrt{2j-1}\sinh(\pi\sqrt{2j-1})}{j!}.}
$$
The series converges by the factorial denominator; alternatively, for its summands (excluding $e^{-1}$), the ratio of successive terms is at most
$$
\frac1{j+1}\exp\!\left(\frac1j+\frac2{2j-1}+\frac\pi{\sqrt{2j-1}}\right)\le\frac3{j+1},\quad j\ge20.
$$
Indeed the log of the successive product ratio is at most $\sum_{k\ge0}(f_k+j-1)^{-1}$; the bound follows by comparing the positive-index tail of $1/(x^2+2j-1)$ with its integral on $[0,\infty)$. Summation through $j=40$, with the remaining tail bounded geometrically, and outward rational Taylor bounds for $\pi$, square roots and exponentials certify
$$
104.6504738378683<S_\infty<104.6504738378684.
$$
This example independently proves extension in a genuinely omitted case even if the general estimates were to fail review. It is not a claim that this signed model produces manifoldlike spacetime.

# 8. Prior art and claim boundary

The following comparison is dated 28 November 2026. The primary claim is the general extension classification in the previously untreated adjacent-index range, not the standard equivalence between extension and bounded variation, nor the definition of complex growth. The older results and direct comparisons are:

- **Surya--Zalel (2020), [2].** Theorem 3.1 and Claims 3.2--3.3 give worst-case row tests and the bounded-variation formulation. Claim 3.8 (arXiv p. 18) gives extension for positive couplings, a single nonzero positive-index coupling of index greater than one, and a gap greater than one between the top two indices; it gives nonextension for nonpositive-real $t_1$ in the degree-one case. The argument explicitly does not settle the general adjacent-index case. Theorem 1 covers it, without phase alignment or a uniform summability assumption. Equation (50) in the arXiv version omits the phase factor in the degree-one leading term; the nonpositive-real conclusion is unchanged.
- **Zalel (2021), [3].** Chapter 5, equations (5.23)--(5.25), pp. 75--76, retains the separated-index sufficient condition. The full relevant parsed text was checked; the server refused page-image retrieval. This is a second primary reference documenting the gap.
- **Georgiou (2005), [4], and Brightwell--Georgiou (2010), [5].** The classical bounded-support antichain limit is already explicitly stated in Georgiou's thesis, Section 3.2. Theorem 1.5 of [5] is stronger in a different direction: uniform classical near-semiorder approximation, including varying support. Theorem 2 above is a complex-measure extension of the bounded-support result, not the first proof of the classical antichain limit. Its proof uses the absolute law and the moment theorem. The infinite-support complex case is not settled here.
- **Dowker--Johnston--Surya (2010), [6], and Dowker--Zalel (2023), [9].** The former connects extension of decoherence functionals to vector measures and gives nonextension examples. The latter, Section III D and Section V, applies row-defect tests to complex transitive percolation on full and reduced trees and adds a specialized test for valency-one nodes. Neither supplies the finite-support adjacent-index classification. Our nonextension statement is on the full labelled history sigma algebra, not all smaller covariant sigma algebras.
- **Janson (2023/24), [7], and the 2026 work on ancestries [8].** Recursive DAG ancestry estimates are established. Lemma 5 uses an elementary coupling robust to history-dependent $O(1/n)$ errors; no claim is made that the unperturbed random-DAG estimates are new.
- **Srivastava--Surya (2026), [10].** Their operator-valued Bell-causality study concerns noncommuting transition algebras, with two orderings forcing commutativity. It neither supplies nor is contradicted by the present scalar result. The abstract of Srivastava's 2025 thesis was also inspected. A related 2026 preprint by Xu [11] cites the 2020 extension criterion for a different response-growth construction; its full text and companion manuscripts were not accessible in this audit. This is an unresolved priority-check limitation, not evidence for absence of overlap.

No exact match for Theorem 1 or for the signed-example limit was located in the targeted searches. This is not exhaustive global novelty clearance. The argument uses standard subset enumeration, stochastic coupling, martingales, Euler products and moment inequalities. The new candidate content is their use to close the specific extension gap, the accompanying robust quantitative bounds, and the exact signed witness. Neither theorem is a derivation of quantum mechanics or gravity; neither rules out n-dependent couplings, infinite support, higher-rank quantum growth, or different continuum observables.

# 9. Verification and reproducibility

The package includes the original finite enumeration checker, replayed for this revision, and an independent-formulation exact checker for the signed-model series. The first compares two natural-poset enumeration methods for stages 0--6 (5,232 configurations across stages), checks 36,624 complex transition rows and 711,613 precursor terms using exact arithmetic and rational modulus intervals, and cross-checks the signed recurrence against direct enumeration through stage 6. The second certifies the displayed interval by rational Taylor enclosures and checks the finite Poisson polynomial representation against the minimal-vertex recurrence through stage 20. These are finite checks, not independent mathematical peer review or proofs of the asymptotic theorems.

The critical proof dependencies are Lemma 4 (exponential moments), Lemma 5 (future base-parent independence from earlier flags) and the summable increment estimate in Section 5. A reviewer should check them directly. All constants in the general theorem may depend on the fixed coupling sequence. No independent review, Lean run, publication or repository mutation was undertaken in this revision.

# References

[1] D. P. Rideout and R. D. Sorkin, *Classical sequential growth dynamics for causal sets*, Phys. Rev. D 61, 024002 (2000). [DOI](https://doi.org/10.1103/PhysRevD.61.024002).

[2] S. Surya and S. Zalel, *A criterion for covariance in complex sequential growth models*, Class. Quantum Grav. 37, 195030 (2020). [DOI](https://doi.org/10.1088/1361-6382/ab987f); [arXiv:2003.11311](https://arxiv.org/abs/2003.11311).

[3] S. Zalel, *Discrete random spacetimes: covariance and quantization in growth dynamics for causal sets*, PhD thesis, Imperial College London (2021). [DOI](https://doi.org/10.25560/93625).

[4] N. Georgiou, *Random structures for partially ordered sets*, PhD thesis, London School of Economics (2005/06). [Thesis](https://etheses.lse.ac.uk/130/1/Georgiou__Random-structures-partially-ordered-sets.pdf); *The random binary growth model*, Random Structures & Algorithms 27, 520--552 (2005). [DOI](https://doi.org/10.1002/rsa.20083).

[5] G. Brightwell and N. Georgiou, *Continuum limits for classical sequential growth models*, Random Structures & Algorithms 36, 218 (2010). [Author manuscript](https://nicholasgeorgiou.webspace.durham.ac.uk/wp-content/uploads/sites/199/2021/04/contlim.pdf).

[6] F. Dowker, S. Johnston and S. Surya, *On extending the quantum measure*, J. Phys. A 43, 505305 (2010). [arXiv:1007.2725](https://arxiv.org/abs/1007.2725).

[7] S. Janson, *The number of descendants in a random directed acyclic graph*, Random Structures & Algorithms (online 2023). [DOI](https://doi.org/10.1002/rsa.21195).

[8] *Ancestries in random d-DAGs* (2026), [arXiv:2606.30475](https://arxiv.org/abs/2606.30475); *Ancestries and Descendants in a Random DAG*, AofA 2026. [DOI](https://doi.org/10.4230/LIPIcs.AofA.2026.7).

[9] F. Dowker and S. Zalel, *Observables for cyclic causal set cosmologies*, Class. Quantum Grav. 40, 155015 (2023). [arXiv:2212.01149](https://arxiv.org/abs/2212.01149).

[10] R. Srivastava and S. Surya, *Implementing Bell causality in quantum sequential growth*, Phys. Rev. D 114, 086007 (2026). [DOI](https://doi.org/10.1103/thx5-dknv).

[11] Y. Xu, *Relational quantum causal processes: exact models, continuum limits, and the boundary of emergent gravity* (2026). [arXiv:2607.26672](https://arxiv.org/abs/2607.26672). Abstract and citation context inspected; full text inaccessible in this audit.
