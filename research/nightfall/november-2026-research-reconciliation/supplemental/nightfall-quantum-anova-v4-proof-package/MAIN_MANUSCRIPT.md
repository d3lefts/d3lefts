---
title: 'Operational Quantum ANOVA IV: Separable Tensorization and Exponential Collective Readout Gain'
author: 'NIGHTFALL research draft — for independent review'
date: '11 November 2026'
geometry: margin=0.92in
fontsize: 11pt
header-includes:
 - \usepackage{amsmath,amssymb,amsthm,mathtools}
 - \usepackage{microtype}
---

# Claim status and abstract

**Status: new manuscript-level derivation with two independently implemented computational checks. Neither external peer review, complete prior-art clearance, nor Lean kernel verification is claimed.** The words *collective advantage* refer to **Bayesian variance reduction**, not necessarily minimum-error binary classification, absolute residual risk, or copy/sample complexity. This draft is not publication authorization.

We establish an exact tensorization theorem for predicting products of independent classical variables encoded into independent quantum registers when the receiver is restricted to **any separable POVM**. The optimal squared-error Bayes gain then equals the product of the individually optimal gains; the theorem includes all LOCC protocols. In contrast, for a family of independently encoded qubits we calculate the fully collective optimum in closed form and give an efficient GHZ-basis circuit attaining it. The collective/separable gain ratio is exponentially large at a sharp asymptotic rate; for pure local encodings, collective gain and separable gain have **different exponential decay exponents**. An exact rational two-qubit witness gives a ratio of $256/175$ and an absolute gain of $16/175$ versus $1/16$. For the same family, **binary Helstrom classification exhibits no collective advantage at all**. Thus the separation is operationally loss-dependent. We relate its precise rate to the geometric-metric spectral visibility operator in NIGHTFALL Quantum ANOVA v3.1.

# 1. Model and decision criterion

For $i=1,\ldots,n$, let $X_i$ be independent finite-valued classical random variables with probability law $p_i$. On quantum register $\mathcal H_i$, encode $x_i$ as a density operator $\rho_{i,x_i}$. The joint conditional state is the *unentangled product*

$$
\rho_x=\bigotimes_{i=1}^n\rho_{i,x_i}.
$$

Choose real centered functions $g_i(X_i)$, each with $\mathbb E g_i=0$, and set $f(X)=\prod_i g_i(X_i)$, with $\mathbb E f=0$. Define the local average and centered signal

$$
 b_i=\mathbb E\rho_{i,X_i},\qquad A_i=\mathbb E[g_i(X_i)\rho_{i,X_i}],
$$

and suppose $b_i\succ0$ (otherwise restrict to its support). Then the average and full signal operators are $B=\bigotimes_i b_i$ and $A=\bigotimes_i A_i$.

A POVM $\{M_y\}$ gives an outcome $Y$. Its optimal posterior-mean quadratic Bayes gain is

$$
 \mathcal G(M):=\operatorname{Var}(f)-\min_{\widehat f(Y)}\mathbb E(f-\widehat f(Y))^2
 =\sum_{y:\,p_y>0}\frac{[\operatorname{Tr}(AM_y)]^2}{\operatorname{Tr}(BM_y)},\quad p_y=\operatorname{Tr}(BM_y).
 \tag{1}
$$

A POVM is *separable* if each effect is a finite sum of positive tensor products $M_y=\sum_j\bigotimes_iF_{i,yj}$, $F_{i,yj}\succeq0$. LOCC is contained in SEP, but the converse does not hold. Let $\mathcal G_{\rm SEP}^{\star}$ and $\mathcal G_{\rm ALL}^{\star}$ be the suprema of (1) over separable and unrestricted POVMs.

Set $L_i=J_{b_i}^{-1}(A_i)$, with $J_b(L)=(bL+Lb)/2$, and denote the single-register operational gain by

$$
 g_i^\star=\operatorname{Tr}(A_iL_i)=\operatorname{Tr}(b_iL_i^2).
 \tag{2}
$$

# 2. Main theorem: separable Bayes gain tensorizes exactly

**Theorem A (universal SEP tensorization).** *For independent sources, locally prepared product states, and any centered product target as above,*

$$
\boxed{\mathcal G_{\rm SEP}^\star(f)=\prod_{i=1}^{n}g_i^\star.}
\tag{3}
$$

*This optimum is achieved by the product of the local Personick spectral measurements. In particular, neither adaptive classical communication nor general separable POVM effects can improve the product gain.*

**Proof.** First let $F_i\succeq0$ be an arbitrary nonzero local positive effect. For any real $t$,

$$
0\le\operatorname{Tr}\!\left[F_i(L_i-tI)b_i(L_i-tI)\right]
=\operatorname{Tr}(F_iL_ib_iL_i)-2t\operatorname{Tr}(F_iA_i)
+t^2\operatorname{Tr}(F_ib_i).
$$

Here $L_ib_i+b_iL_i=2A_i$. Minimizing this nonnegative quadratic polynomial over $t$ proves the pointwise *local dual certificate*

$$
\boxed{\frac{[\operatorname{Tr}(A_iF_i)]^2}{\operatorname{Tr}(b_iF_i)}\le
\operatorname{Tr}(H_iF_i),\qquad H_i=L_ib_iL_i\succeq0.}
\tag{4}
$$

Consider first a POVM consisting of positive product effects $M_y=\bigotimes_i F_{i,y}$. Because $A,B$ and $M_y$ factor, its $y$th contribution to (1) is the product of the $n$ local ratios in (4). Multiplying (4) and summing therefore gives

$$
\mathcal G(M)\le
\sum_y\operatorname{Tr}\!\left[\left(\bigotimes_i H_i\right)M_y\right]
=\operatorname{Tr}\bigotimes_i H_i=\prod_i g_i^\star.
\tag{5}
$$

For a general separable POVM, refine each $M_y=\sum_j\bigotimes_iF_{i,yj}$ into labeled outcomes $(y,j)$. The refinement is a valid POVM and cannot decrease the gain, by the scalar Cauchy--Schwarz inequality

$$
\frac{(\sum_j s_j)^2}{\sum_j t_j}\le\sum_{j:t_j>0}\frac{s_j^2}{t_j},\quad t_j\ge0.
$$

The product-effect bound (5) applies to the refinement, hence to the original POVM. This establishes the upper bound for *every* SEP measurement, including the LOCC subclass. Finally, for the tensor product of the local spectral POVMs of $L_i$, the posterior factorizes and $\mathbb E[f\mid Y]=\prod_i\mathbb E[g_i\mid Y_i]$. Taking the square and expectation gives precisely $\prod_i g_i^\star$. Equality follows. $\square$

**Scope.** The theorem requires source independence, local state preparation, a scalar centered *product* target and squared-error Bayes loss. It does not assert tensorization for arbitrary correlated classical sources, sums of products, Shannon information, Helstrom binary-loss risk, or unrestricted quantum POVMs.

# 3. Explicit quantum readout separation

Fix $p,q>0$ with $p+q=1$, $0<a\le\sqrt{pq}$, and take independent uniform signs $X_i\in\{-1,+1\}$. On each qubit set

$$
\rho_{i,x}=\begin{pmatrix}p&xa\\xa&q\end{pmatrix}
=b+xa\sigma_x,\qquad b=\begin{pmatrix}p&0\\0&q\end{pmatrix}.
\tag{6}
$$

These are density operators because their determinants equal $pq-a^2\ge0$. The joint conditional states are product states, each single-register average is $b$, and the target is the parity $f=\prod_i X_i$. Its average and signal are

$$
 B=b^{\otimes n},\qquad A=a^n\sigma_x^{\otimes n}.
\tag{7}
$$

The local symmetric logarithmic derivative is $L_1=2a\sigma_x$, so $g_i^\star=4a^2$. Theorem A therefore gives the **exact optimum over all separable POVMs**

$$
\boxed{\mathcal G_{\rm SEP}^\star=(4a^2)^n.}
\tag{8}
$$

Write $w_z=p^{n-|z|}q^{|z|}$ for a computational word $z\in\{0,1\}^n$; its complement is $\bar z$. The full Personick operator $L=J_B^{-1}(A)$ has only the off-diagonal matrix elements

$$
\langle z|L|\bar z\rangle=
\frac{2a^n}{w_z+w_{\bar z}}.
\tag{9}
$$

Consequently the GHZ-like orthonormal vectors

$$
|\phi_z^\pm\rangle=\frac{|z\rangle\pm|\bar z\rangle}{\sqrt2}
\tag{10}
$$

are eigenvectors of $L$ with the eigenvalues $\pm2a^n/(w_z+w_{\bar z})$. Taking one representative $z$ of each complementary pair, their spectral projectors form an optimal joint POVM. It is implemented by applying $n-1$ CNOT gates (one control with the other qubits as targets), then a Hadamard to the control and computational-basis measurement. Thus the optimal collective readout is a concrete **$O(n)$-gate Clifford circuit**, followed by classical posterior-mean decoding.

**Theorem B (exact collective gain).** *For (6)--(7),*

$$
\boxed{\mathcal G_{\rm ALL}^\star
=2a^{2n}\sum_{k=0}^n\binom nk
\frac{1}{p^{n-k}q^k+p^kq^{n-k}}.}
\tag{11}
$$

*If $n=2$ this obeys*

$$
\frac{\mathcal G_{\rm ALL}^\star}{\mathcal G_{\rm SEP}^\star}
=\frac{1}{4(p^2+q^2)}+\frac{1}{8pq}
=1+\frac{(p-q)^4}{8pq(p^2+q^2)}.
\tag{12}
$$

*Hence every nonmaximally mixed average $p\ne q$ gives a strict two-qubit separation, despite independent inputs and product-state preparations.*

**Proof.** The global optimum is $\operatorname{Tr}(A J_B^{-1} A)$. Because $B$ is diagonal, $J_B^{-1}$ multiplies an entry $A_{zz'}$ by $2/(w_z+w_{z'})$. The only nonzero entries of $A$ connect complementary words, each with amplitude $a^n$, giving (11). Equation (12) follows by direct two-qubit simplification. The GHZ measurement (10) is optimal because it is the spectral projective measurement of $J_B^{-1}A$, proving attainability independently of any relaxation. $\square$

**Exact rational witness.** Choose

$$
 p=\tfrac78,\qquad q=\tfrac18,\qquad a=\tfrac14,\qquad n=2.
$$

Each local conditional density matrix is **strictly positive** with determinant $pq-a^2=3/64$. Both input signs are independent and unbiased. Exact calculations yield

$$
\boxed{\mathcal G_{\rm SEP}^\star=\frac1{16},\quad
\mathcal G_{\rm ALL}^\star=\frac{16}{175},\quad
\frac{\mathcal G_{\rm ALL}^\star}{\mathcal G_{\rm SEP}^\star}=\frac{256}{175},\quad
\mathcal G_{\rm ALL}^\star-\mathcal G_{\rm SEP}^\star=\frac{81}{2800}.}
\tag{13}
$$

Thus joint measurement gains $46.2857\ldots\%$ more recoverable variance. The **risk** is $1-G$, so this is a variance-reduction advantage, not a $46\%$ reduction in residual MSE.

# 4. Sharp exponential-rate theorem and geometric spectral bridge

Let $r=p/q$ and $K\sim\operatorname{Binomial}(n,1/2)$. From $p^{n-k}q^k+p^kq^{n-k}=2(pq)^{n/2}\cosh[(k-n/2)\log r]$, (11) becomes

$$
\boxed{\mathcal G_{\rm ALL}^\star=
\left(\frac{2a^2}{\sqrt{pq}}\right)^n
\mathbb E\!\left[\operatorname{sech}\big((K-n/2)\log r\big)\right].}
\tag{14}
$$

The geometric Petz energy of the pure $n$-fold interaction, using the notation of v3.1 Theorem 3, is **exactly**

$$
\epsilon_{[n]}=\left(\frac{2a^2}{\sqrt{pq}}\right)^n.
\tag{15}
$$

Hence (14) explicitly resolves the previously unquantified factor between geometric interaction visibility $\epsilon_{[n]}$ and operational SLD gain $\gamma_{[n]}$:

$$
\frac{\gamma_{[n]}}{\epsilon_{[n]}}
=\mathbb E[\operatorname{sech}((K-n/2)\log r)].
\tag{16}
$$

In this family, the geometric upper bound is therefore *exponentially sharp*, losing only a polynomial factor for fixed $p\ne q$. This is a concrete transfer from the existing geometric spectral decomposition to a sharp operational readout law.

**Theorem C (sharp exponential gain separation).** *For any fixed $p,q\in(0,1)$ with $p+q=1$ and $p\ne q$, and for any $a\in(0,\sqrt{pq}]$,*

$$
\boxed{\lim_{n\to\infty}\frac1n\log\frac{\mathcal G_{\rm ALL}^\star}{\mathcal G_{\rm SEP}^\star}
=\log\frac1{2\sqrt{pq}}>0.}
\tag{17}
$$

*More precisely, for $t=|\log(p/q)|>0$ and $\delta_n=0$ for even $n$, $\delta_n=1/2$ for odd $n$,*

$$
\boxed{\frac{\mathcal G_{\rm ALL}^\star}{\mathcal G_{\rm SEP}^\star}
=\frac{c_{\delta_n}(p,q)+o(1)}{\sqrt n}
\left(\frac1{2\sqrt{pq}}\right)^n,\quad
c_{\delta}=\sqrt{\frac{2}{\pi}}\sum_{j\in\mathbb Z}
\operatorname{sech}((j+\delta)t).}
\tag{18}
$$

*Both positive constants are finite. In particular, the improvement is exponential, with an exact exponent and an explicit parity-dependent prefactor.*

**Proof.** Divide (14) by (8):

$$
R_n:=\frac{\mathcal G_{\rm ALL}^\star}{\mathcal G_{\rm SEP}^\star}
=\left(\frac1{2\sqrt{pq}}\right)^n
\mathbb E[\operatorname{sech}((K-n/2)\log r)].
\tag{19}
$$

For $t>0$, $\operatorname{sech}(tj)\le2e^{-t|j|}$. The binomial probabilities for $K=n/2+j$ are at most the central mass, which is $O(n^{-1/2})$; for each *fixed* integer $j$ (even $n$) or half-integer $j$ (odd $n$), the local central limit theorem gives $\sqrt n\Pr(K=n/2+j)\to\sqrt{2/\pi}$. Dominated convergence on the lattice yields the explicit constants in (18), and (17) follows. For a non-asymptotic check, the same formula and $\operatorname{sech}\le1$ imply the upper bound $R_n\le(2\sqrt{pq})^{-n}$; for even $n$, retaining only $K=n/2$ gives $R_n\ge(2\sqrt{pq})^{-n}\binom{n}{n/2}/2^n$. $\square$

**Pure-state corollary (different decay exponents).** If $a=\sqrt{pq}$, both local encoding states are pure, but the average $b$ is full-rank. Put $c=2\sqrt{pq}\in(0,1)$. Equations (8), (14), and (18) give

$$
\boxed{\mathcal G_{\rm SEP}^\star=c^{2n},\quad
\mathcal G_{\rm ALL}^\star
=\frac{c_{\delta_n}(p,q)+o(1)}{\sqrt n}\,c^n.}
\tag{20}
$$

Thus the collective readout changes the decay exponent of recoverable squared-error information from $2|\log c|$ to $|\log c|$, up to a $\sqrt n$ correction.

# 5. Loss-dependent separation: no Helstrom advantage

The same qubit parity ensemble gives **no global improvement whatsoever** for optimum $0$--$1$ classification of the parity. Indeed the signed state difference is $A=a^n\sigma_x^{\otimes n}$, so $\|A\|_1=(2a)^n$. Helstrom's binary theorem gives

$$
\boxed{P_{\rm succ,ALL}=\tfrac12[1+(2a)^n].}
\tag{21}
$$

Measuring $\sigma_x$ independently on every qubit, then multiplying the signs, attains exactly the same probability; therefore

$$
\boxed{P_{\rm succ,SEP}=P_{\rm succ,ALL},\qquad
\mathcal G_{\rm SEP}^\star<\mathcal G_{\rm ALL}^\star\text{ for }n=2,\ p\ne q.}
\tag{22}
$$

This is a change in optimal measurement **caused by the loss function**, not by entangled preparations, correlated classical inputs, or differences in the binary Helstrom performance. A GHZ-basis measurement collects outcome-specific posterior magnitudes, which the binary decision rule discards.

# 6. Audits, antecedents, and what has not been established

## 6.1 Exact and independent audits

- `checker_exact.py` computes (11) directly with Python rational arithmetic and independently enumerates the GHZ POVM's physical Born probabilities and signed target moments. It verifies exact equality for four local source families, $n=1,\dots,8$, and validates non-asymptotic exponential bounds for $n=2,\dots,50$ without floating-point computation. It checks the values in (13) exactly.
- `checker_adversarial.py` constructs the actual $2^n$ product density matrices and label priors for $n=2,3,4$, solves the full global Lyapunov equation numerically, evaluates the resulting spectral projective POVM by Born probabilities, and independently tests 900 randomly generated separable POVMs. No numerical test substitutes for Theorem A's positive-operator dual proof.
- `run_audits.sh` replays both checks; `SHA256SUMS` binds source and saved outputs. The original v3.1 manuscript and all prior evidence remain separate; this v4 package does not assert new Lean certificates.

## 6.2 Literature comparison checked 11 November 2026

The following sources are particularly important; these are **not** endorsements or an exhaustive prior-art clearance.

1. Personick, *Application of quantum estimation theory to analog communication over quantum channels* (1971), DOI `10.1109/TIT.1971.1054643`: optimal scalar squared-loss Bayes estimator.
2. Guță and Butucea, *Quantum U-statistics* (2010), https://arxiv.org/abs/1004.2452 : quantum Hoeffding projections (the older v3.1 machinery).
3. Tsang, *Generalized conditional expectations for quantum retrodiction and smoothing* (2022), DOI `10.1103/PhysRevA.105.042213`: conditional expectation in Jordan geometry.
4. Fung and Chau, *Getting Information on Independently Prepared Quantum States -- When Are Individual Measurements as Powerful as Joint Measurements?* (2008), https://arxiv.org/abs/0808.2701 : proves that independent local measurements suffice for **Shannon mutual information about all independent input labels**, a different operational target; Section II explicitly specifies Shannon mutual information. Our result is instead *quadratic Bayes gain about the joint nonlinear parity*, where local information tensorization does not imply global optimality.
5. Croke and Barnett, *Difficulty of distinguishing product states locally* (2017), DOI `10.1103/PhysRevA.95.012337`: related nonlocality-without-entanglement phenomena, using different source ensembles and discrimination criteria.
6. Ha and Kim, *Quantum data hiding with two-qubit separable states* (updated 3 Nov 2026), https://arxiv.org/abs/2512.15095 : significant recent prior art for separable-state data hiding under discrimination.
7. Qingtian Miao, *Reading long-range information from a separable quantum record requires entangled measurements*, arXiv:2611.14295, **submitted 10 Nov 2026**, https://arxiv.org/abs/2611.14295 : independently encoded probe record and distant-spin parity discrimination with a graph/percolation threshold. This is a near-contemporaneous related development, but its claimed advantage concerns classification and correlated parity constraints rather than an exact SEP squared-loss tensorization theorem for fully independent input bits.
8. *Adaptive Local Measurements For Quantum Learning Can Exponentially Outperform Nonadaptive Global Measurements*, arXiv:2610.38922 (Oct 2026), https://arxiv.org/abs/2610.38922 : a contrasting adaptive-vs-nonadaptive measurement separation under a different unknown-parameter model.

**Novelty status.** I did not locate an identical statement of Theorems A--C or their exact $c^n$ versus $c^{2n}$ Bayesian gain exponent in the targeted search. These theorems may nevertheless be implicit in preexisting results. The general phenomenon that collective measurements can beat separable ones on separable or product-state ensembles was already known; this manuscript does not claim to discover that phenomenon. The potential contribution is the **exact all-SEP tensorization certificate**, explicitly optimized GHZ readout, *sharp rate* and loss-dependent no-Helstrom-gap contrast under independent classical source bits.

## 6.3 Limitations and independent review gates

This is a *one-shot* target-specific prediction statement. Large multiplicative gains can coexist with vanishing absolute gain; neither a polynomial-time quantum computational separation nor a fixed-accuracy many-copy sample-complexity separation has been established. The global GHZ measurement is entangling, but the encoded states are not. The local source is independent; the parity-conditioned mixtures are correlated. The strongest near-contemporaneous sources above require expert side-by-side comparison for global priority. A separate mathematician should audit the SEP dual inequality and the $n\to\infty$ asymptotic; a quantum-information specialist should review physical attainability and preexisting separable-measurement tensorization literature. None has been represented as completed external review.

# 7. Discovery graph

**Problem:** Does the ANOVA local spectral characterization impose a new measurement-resource limit?  
**Representation:** scalar squared-loss gain as $\sum_y(\operatorname{Tr}AM_y)^2/\operatorname{Tr}BM_y$.  
**Mechanism:** positivity of $(L_i-tI)b_i(L_i-tI)$ gives a dual bound for *every positive local effect*.  
**Operator:** multiply these local dual inequalities on every separable product effect; refine sums by Cauchy--Schwarz.  
**Construction:** independent binary signs with local noncommuting density matrices $b\pm a\sigma_x$.  
**Certificate:** exact rational witness, GHZ spectral eigenbasis, sharp binomial/central-limit expression, two independent software audits.  
**Limitation:** loss-dependent single-copy variance reduction, not binary discrimination, rate of MSE, or globally certified priority.  
**Transfer:** spectral geometric energy from Quantum ANOVA v3.1 is the precise exponential envelope of the SLD operational gain; noncommutativity creates a measurement-resource gap even when state preparation is product.
