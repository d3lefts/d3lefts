# Localized Structural Information and Adaptive Spectral Restoration

**Devin J. Wright — Independent researcher**  
NIGHTFALL research, manuscript v4.1 · 28 November 2026  
Author-side revision; not submitted. Certification scope and reproducibility are specified in Appendix A.

## Abstract

We give a deterministic original-coordinate simulation theorem for bounded low-degree polynomials under arbitrary mixtures of affine binary-code cosets. Rather than requiring small global dependence, the method pays for local dual constraints by their rank increments, restores uniform conditional derivative moments, and controls spectral collisions by weighted Fourier energy. For a dual code \(D\), write \(r(A)=\dim\{v\in D:\operatorname{supp}v\subseteq A\}\). For each threshold \(L>0\), there is a unique least deletion set \(S_L\) after which every residual dual rank density is at most \(1/L\). Its size is determined by the generalized Hamming weights of \(D\). If the uniform-cube influence law has exponent \(\alpha>1\), this yields a single deterministic tree with squared risk at most \(\tau\) simultaneously for every coset mixture, using at most \(\min(n,|S_L|+\lfloor t/(1-c/L)\rfloor)\) queries, with explicit \(t=O(\tau^{-(\alpha-1)})\) for fixed degree and influence parameters. A complementary rank-profile theorem gives the exact envelope of the rank-accounting inequality without a global density assumption. For quadratics we give weighted modes throughout the density range below \(1/2\), with inverse-linear error dependence. Applications include cycle-space laws on graphs with bridges, distributional proxies and query-local latent representations. The code filtration and generalized Hamming weights are classical; the contribution investigated here is their use in rank-paid adaptive simulation. The fixed weighted restoration modes and two transfer/specialization results have pinned Lean receipts; the additional localized and variable-mode results are author-side proofs.

**Keywords:** decision-tree complexity; Boolean Fourier analysis; affine sources; generalized Hamming weights; rank density; influence; adaptive simulation.

## 1. Introduction and results

The Aaronson–Ambainis influential-variable framework [1–4] converts uniform-cube influence into deterministic approximation by sequential coordinate queries. Its product-law argument does not directly apply to dependent inputs: a restricted polynomial can have a large ambient Fourier spectrum whose characters collide on an affine source. Global common information [5,8] offers a different sufficient simulation budget, but may be large even when low-degree moments are locally simple.

Adaptive spectral restoration (ASR) addresses this issue by using the known dual code to repair low-weight residual relations. The primary query is chosen by the ambient uniform influence law; repairs reveal original coordinates, each charged against a dual-rank gain. The algorithm never receives parity or latent queries for free.

The main results are:

| Result | Dependence budget | Status |
|---|---|---|
| Weighted ASR, Theorem 1 | \(t/(1-c\rho)\) for globally sparse dual rank | Fixed modes Lean-certified [9] |
| Canonical core, Theorem 2 | \(|S_L|\), exact minimum prefix deletion for residual density \(1/L\) | Author-side |
| Rank-profile and localized simulation, Theorems 3–4 | Exact rank-accounting envelope or a prefix plus residual budget | Author-side |
| Variable quadratic modes, Theorem 5 | \(c_m=2+2/m,\ K_m=m/2\), all \(\rho<1/2\) | Author-side; fixed \(m=4\) risk already certified |
| Graph and proxy applications, §6 | Bridge count plus cycle-space budget; additive bounded-loss discrepancy | Six-edge and fixed-mode proxy endpoints certified [9]; extensions author-side |
| Local representation and stratification, §7 | All latent reads paid through original-coordinate recovery | Author-side |

The core result is an application of the supermodular support-rank filtration associated with generalized Hamming weights [6,7]. We do not claim to have introduced those invariants. The new simulation consequences enlarge the source family of the fixed weighted theorem; they do not assert optimal query complexity or domination of every existing simulation technique.

## 2. Model, notation and imported influence hypothesis

Let \(E=[n]\), \(C\leq\mathbb F_2^E\), and \(D=C^\perp\), using the usual binary dot product. Binary words \(z\) correspond to signs \(x_i=(-1)^{z_i}\). For \(S\subseteq E\), write \(\chi_S(z)=(-1)^{\sum_{i\in S}z_i}\). Let \(f:\mathbb F_2^E\to[0,1]\) be an ambient-cube polynomial of Fourier degree at most \(d\geq2\). Boundedness only on the support of the input law is insufficient for the theorem.

A law \(P\) is **\(C\)-invariant** if \(P(z+u)=P(z)\) for every \(u\in C\); equivalently, it is a mixture of uniform laws on affine \(C\)-cosets. The code and polynomial are known to the algorithm. The mixture weights and coset are not supplied. A tree queries individual original bits, with deterministic choices and leaves in \([0,1]\); its depth is the maximum number of bit queries on any input in the entire cube. Computation and storage between queries are unrestricted.

For \(A\subseteq E\), define \(D[A]=\{v\in D:\operatorname{supp}v\subseteq A\}\), \(r_D(A)=\dim D[A]\) and

\[
\rho(D)=\max_{\varnothing\ne A\subseteq E}\frac{r_D(A)}{|A|}.
\]

The maximum over an empty collection is zero. Write \(r=r_D\) when the code is clear. Let \(d_j(D)\) be the minimum support cardinality of a \(j\)-dimensional subcode, for \(0\le j\le\dim D\), with \(d_0=0\).

**Influence hypothesis \(\mathcal I(d,a_d,\alpha)\).** In every finite dimension up to \(n\), for every nonconstant degree-\(\leq d\) function \(g\) bounded in \([0,1]\) on the full cube, with \(U\) uniform,

\[
\max_i I_i^U(g)\geq a_d\operatorname{Var}_U(g)^\alpha,\qquad
I_i^U(g)=\mathbb E_U\left[\left(\frac{g(z)-g(z+e_i)}2\right)^2\right],
\quad a_d>0,\ \alpha>1.
\]

This is an imported mathematical premise, explicitly present in the certified ASR theorem, not an influence theorem re-proved by its Lean file. Restricting a bounded polynomial preserves its ambient boundedness and degree. One may also use the hypothesis in dimension \(n\) and extend a restriction by dummy variables, since the influences of those variables vanish.

Two concrete inputs are available. The finite-product quadratic inequality of [8] gives \(\operatorname{Var}(g)^2\leq105.42\,B^2\max_i I_i^U(g)\) for \(|g|\leq B\); centering at \(1/2\) gives \(\alpha=2,\ a_2=4/105.42\). The sharper general-degree statement of Turturean [2, Cor. 1.2] uses full-flip squared influence; dividing by four gives \(\alpha=5/2,\ a_d=2\sqrt{15}/(125\pi^4 d^6)\) in our convention. The two inputs are alternatives, not cumulative assumptions.

Put \(\beta=\alpha-1>0,\ \kappa=a_d/d^\alpha\). For a weighted collision factor \(K\geq1\) and target \(\tau>0\) define

\[
R_K(t)=K\big[(4/d)^\beta+\beta\kappa t\big]^{-1/\beta},\qquad
t_K(\tau)=\left\lceil\frac{(K/\tau)^\beta-(4/d)^\beta}{\beta\kappa}\right\rceil_+ ,
\tag{1}
\]

where \(\lceil y\rceil_+=\max(0,\lceil y\rceil)\). This nonnegative integer guarantees \(R_K(t_K(\tau))\leq\tau\), including the zero-round case.

## 3. Rank-paid restoration

### 3.1. Residual dual and paid closure

For a fixed read set \(A\), write \(B=E\setminus A\), \(D^A=\pi_B D\), and \(C_A=\pi_B(C\cap\{z:z|_A=0\})\), with \(\pi_B\) denoting coordinate projection. Then \(D^A=C_A^\perp\). Indeed, the easy inclusion follows from the dot product. Conversely, a linear functional on \(C\) induced by a residual vector orthogonal to \(C_A\) vanishes on the kernel of \(\pi_A|_C\), so factors through \(\pi_A C\); extend that factor to \(\mathbb F_2^A\) to obtain a lift in \(D\).

For \(J\subseteq B\) the words of \(D^A\) supported on \(J\) are the image under \(\pi_B\) of \(D[A\cup J]\), with kernel \(D[A]\). Thus

\[
r_{D^A}(J)=r_D(A\cup J)-r_D(A).
\tag{2}
\]

An adaptive history fixes a cylinder, because its query decisions are deterministic functions of previous answers. Conditional on any history of positive mass, the residual input is \(C_A\)-invariant. This holds for every invariant input law and does not require observing the coset label.

For a real charge coefficient \(c>0\), call \(A\) **paid-closed** if every nonempty \(J\subseteq E\setminus A\) obeys

\[
|J|>c\big(r_D(A\cup J)-r_D(A)\big).
\tag{3}
\]

To close \(A\), choose a nonempty violating \(J\) in a fixed deterministic order, query all its bits and repeat. Strict coordinate growth ensures termination. When \(c\rho(D)<1\), the empty set is already closed. Without this assumption we first perform closure on the empty history.

If \(c\geq2d-2\), (2)–(3) exclude every nonzero residual word of weight at most \(2d-2\), since its support has residual rank at least one. Hence a residual character of any such nonzero weight has mean zero under every conditional invariant law. The average of a character is zero unless its indicator belongs to \(D^A\): translation by a word of \(C_A\) on which the character is negative cancels its average.

### 3.2. Weighted spectral estimate

At a closed history \(h\), let \(g_h\) be the restricted polynomial, with Fourier coefficients \(a_S\) on the unread cube. Write

\[
\Psi(h)=\sum_{i\notin A}I_i^U(g_h)=\sum_{S\ne\varnothing}|S|a_S^2.
\tag{4}
\]

The constant coefficient is the conditional mean under every invariant conditional law because all nonzero supports of size at most \(d\) have zero mean. Partition the remaining Fourier supports by their classes modulo \(D^A\). On a uniform affine coset of \(C_A\), characters in different classes are orthogonal and those in one class agree up to a sign. The conditional squared error of the constant prediction is therefore a sum over nonconstant fibers \(F\) of squared signed coefficient sums, or the corresponding mixture average.

Distinct supports in any such fiber are disjoint: intersection would make their nonzero symmetric difference have weight at most \(2d-2\). Their sizes sum to at least \(2d-1\), so each has size at least \(d-1\) if the fiber has more than one element, with at most one of size \(d-1\). If a fiber has \(j\) disjoint nonempty supports, their \(j-1\) differences relative to one member are linearly independent and supported on their union \(J\). By (2), \(r(A\cup J)-r(A)\ge j-1\). Closure forces

\[
\sum_{S\in F}|S|>c(j-1)\qquad(j\ge2).
\tag{5}
\]

The same inequality holds for every subfiber of size at least two. Weighted Cauchy–Schwarz gives, independently of the affine signs,

\[
\left(\sum_{S\in F}\pm a_S\right)^2
 \leq \left(\sum_{S\in F}|S|^{-1}\right)\sum_{S\in F}|S|a_S^2 .
\tag{6}
\]

Thus whenever the reciprocal-support sum is bounded by \(K\), the conditional squared risk of the constant prediction is at most \(K\Psi(h)\).

The certified fixed modes [9] are
\[
(d,c,K)=(2,5/2,2),\qquad
d\geq3,\quad c=2d-2,\quad K=1 .
\tag{7}
\]
For the quadratic case, (5) permits at most four pairs and excludes a singleton with two pairs. For \(d\ge3\), four disjoint supports would have union size at most \(4d\le3c\), so at most three remain. For \(d=3\), a size-two support with two size-three partners costs eight and gains at least two ranks, excluded at \(c=4\); for \(d\ge4\) all members of a nonsingleton fiber have size at least three. In each case \(|F|\le K|S|\) for every member \(S\), implying (6) with the stated \(K\). The formalized weighted proof uses the equivalent row bound and \(2|a_Sa_T|\le a_S^2+a_T^2\).

### 3.3. Primary queries and drift

At each paid-closed checkpoint with \(\Psi(h)>0\), choose a maximum uniform-influence unread coordinate \(i\); break ties deterministically. Parseval and degree give \(\Psi(h)\le d\operatorname{Var}_U(g_h)\), so the hypothesis yields \(I_i^U(g_h)\ge\kappa\Psi(h)^\alpha\). Such an unread coordinate exists; if the potential is zero the restricted polynomial is constant and no further query is necessary. Query the primary bit and restore paid closure before the next round. After at most \(t\) primary rounds output the constant Fourier coefficient at the last checkpoint.

The choice uses only the code, polynomial and observed bits. In particular the algorithm does not use the conditional input law. To verify the drift, the square of the half-flip derivative at coordinate \(i\) has degree at most \(2d-2\): products of Fourier terms containing \(i\) cancel it in the symmetric difference. Its conditional expectation at a closed checkpoint equals its uniform expectation because all its nonconstant residual characters have zero mean. Equivalently, the conditional expectation of the sum of **original** squared derivatives on unread coordinates equals \(\Psi(h)\); the original and restricted half-flip derivatives agree on the history cylinder at every unread coordinate. Revealing more coordinates deletes nonnegative terms from that original unread sum, including the primary derivative; it does not introduce new terms. Taking conditional expectations and then averaging over histories gives

\[
u_{s+1}\le u_s-\kappa\mathbb E[\Psi(h_s)^\alpha]\le u_s-\kappa u_s^\alpha,\qquad
u_s=\mathbb E_P\Psi(h_s),
\tag{8}
\]
by convexity. Stopped histories are carried forward with zero potential. At every closed checkpoint, including after initial closure, \(\Psi\le d\operatorname{Var}_U(g_h)\le d/4\). For positive successive \(u_s\), convexity of \(v^{-\beta}\) and (8) give \(u_{s+1}^{-\beta}\ge u_s^{-\beta}+\beta\kappa\); once zero, the potential stays zero. Hence \(u_t\le[(4/d)^\beta+\beta\kappa t]^{-1/\beta}\). Combining (6) with total expectation proves \(R_K(t)\).

Each repair costs at most \(c\) times its rank gain. Primary steps cost at most one query each, and rank is monotone. Telescoping from the empty set, including any initial closure, gives the pathwise accounting inequality

\[
|A|\le t+c\,r_D(A).
\tag{9}
\]

All queried coordinates are new, so depth is also at most \(n\). The leaf constant coefficient is an ambient uniform mean, hence in \([0,1]\). These arguments hold simultaneously for all invariant laws, including laws concentrated on different cosets.

**Theorem 1 (weighted ASR).** Under (7), \(\mathcal I(d,a_d,\alpha)\), and \(c\rho(D)<1\), for every integer \(t\ge0\) there exists a single deterministic original-bit tree with depth at most \(\min(n,\lfloor t/(1-c\rho(D))\rfloor)\) and squared risk at most \(R_K(t)\) for every \(C\)-invariant law. Taking \(t=t_K(\tau)\) gives target squared risk \(\tau\).

*Proof.* The empty history is paid-closed; apply (3)–(9) and rearrange \(|A|\le t+c\rho(D)|A|\). The finite tree is constructed independently of the law. The fixed-mode theorem and exact ceiling endpoint are kernel-certified in [9].

## 4. Canonical minimum density-restoration core

For any real \(L>0\) define \(F_L(A)=Lr_D(A)-|A|\) and let \(S_L\) be the intersection of all maximizing subsets of \(E\). We use \(L\) only for the reciprocal density threshold, not for code dimension or tensor depth.

**Theorem 2 (least restoration core).** The set \(S_L\) is the unique inclusion-least deletion set \(S\) satisfying \(\rho(D^S)\le1/L\), and hence the unique minimum-cardinality such set. Its cardinality is
\[
|S_L|=\min\{d_j(D): Lj-d_j(D)=\max_{0\le k\le\dim D}(Lk-d_k(D))\}.
\tag{10}
\]
Moreover, \(0<L_1\le L_2\) implies \(S_{L_1}\subseteq S_{L_2}\). Ties, empty codes and empty ground sets are allowed.

*Proof.* Since \(D[A]\cap D[B]=D[A\cap B]\) and \(D[A]+D[B]\subseteq D[A\cup B]\), the dimension formula shows \(r(A)+r(B)\le r(A\cap B)+r(A\cup B)\). Thus \(F_L\) is supermodular and its maximizers are closed under intersection and union. In particular \(S_L\) is itself a maximizer. For every \(J\subseteq E\setminus S_L\), maximality and (2) give \(r_{D^{S_L}}(J)\le |J|/L\).

Conversely, any feasible deletion \(S\) has \(F_L(S\cup J)\le F_L(S)\) for all \(J\). Supermodularity therefore yields
\[
F_L(S\cap S_L)\ge F_L(S)+F_L(S_L)-F_L(S\cup S_L)\ge F_L(S_L).
\]
The intersection is also a maximizer, so \(S_L\subseteq S\). This proves the minimum-deletion statement; it says nothing about minimum total query complexity.

If \(r(A)=j\), then \(|A|\ge d_j\) and \(F_L(A)\le Lj-d_j\). Conversely, the support of a minimum \(j\)-dimensional subcode has size \(d_j\) and rank at least \(j\), so its surplus is at least \(Lj-d_j\). The maximum values agree. At a maximizing \(j\), a minimum support must have rank exactly \(j\), since \(L>0\) and a larger rank would exceed the maximum. Each maximizing set likewise has cardinality exactly \(d_{r(A)}\). Taking the smallest cardinality establishes (10).

For nesting, set \(A=S_{L_1}\) and \(B=S_{L_2}\). Supermodularity at \(L_1\), monotonicity of \(r\), and maximality at \(L_2\) give
\[
 F_{L_1}(A)-F_{L_1}(A\cap B)
 \le F_{L_1}(A\cup B)-F_{L_1}(B)
 \le F_{L_2}(A\cup B)-F_{L_2}(B)\le0 .
\]
Thus \(A\cap B\) maximizes \(F_{L_1}\); its least maximizer is \(A\), so \(A\subseteq B\). ∎

Equation (10) is the support-rank form of established code-filtration and generalized-weight geometry [6,7]. The minimizer can in principle be found by submodular minimization of \(-F_L\); no polynomial-time implementation or bit-complexity bound is claimed here. For threshold selection the core changes only at intersections of the finitely many affine functions \(Lj-d_j\). The least-maximizer convention resolves breakpoints exactly; one must not silently replace it by the union of maximizers.

## 5. Simulation without globally sparse dual rank

### 5.1. Localized simulation

**Theorem 3 (exceptional core).** Assume the model and influence hypothesis of §2 and one of (7). For every binary code \(C\), every \(L>c\) and \(\tau>0\), a single deterministic original-bit tree, independent of \(P\), achieves \(\mathbb E_P[(f-T)^2]\le\tau\) for every \(C\)-invariant law with depth at most

\[
Q_{\rm core}(L)=\min\left(n,\ |S_L|+\left\lfloor\frac{t_K(\tau)}{1-c/L}\right\rfloor\right).
\tag{11}
\]

*Proof.* Query all bits of \(S_L\) in a fixed order. Before any law is selected, construct a subtree for **every** assignment \(h\in\mathbb F_2^{S_L}\) using Theorem 1 on the residual code and restricted polynomial. The residual density is at most \(1/L\) by Theorem 2, independent of \(h\). All restrictions remain bounded and have degree at most \(d\). Each subtree works for every invariant law on the residual cube. For a particular \(P\), every positive-mass prefix history has such an invariant conditional law by §3.1, so averaging its subtree risk yields the target. A zero-mass history for one law is not discarded: it already has a valid subtree and may occur under another law. Each path costs the prefix plus the residual tree and at most \(n\). ∎

We may minimize (11) over \(L>c\); the set of attainable integer bounds is nonempty and finite-valued, so a minimum exists. A small core and a fixed positive slack \(1-c/L\) give a dimension-independent or sublinear bound even when \(\rho(D)=1\). The minimum core is optimal for the specified threshold, not necessarily for the combined prefix-plus-restoration cost over all possible adaptive strategies.

### 5.2. Exact rank-profile envelope

**Theorem 4 (rank-profile ASR).** Under §2 and (7), with no density hypothesis, define for \(t\in\mathbb Z_{\ge0}\)
\[
H_c(D,t)=\max\{|A|:|A|-c r_D(A)\le t\}
 =\max_{\substack{0\le j\le\dim D\\d_j(D)\le t+cj}}\min(n,\lfloor t+cj\rfloor).
\tag{12}
\]
There exists a single deterministic tree of depth at most \(H_c(D,t_K(\tau))\) with risk at most \(\tau\) for every invariant law.

*Proof.* Start with the initial paid closure, then run §3 for \(t=t_K(\tau)\). The initial closure still has \(\Psi\le d/4\), so (8)–(9) apply without a global density bound. Equation (9) gives the first envelope. For its exact formula, a feasible set with rank \(j\) has \(d_j\le |A|\le t+cj\), yielding the upper bound in (12). For the reverse direction, take a minimum \(j\)-subcode support with \(d_j\le t+cj\); enlarge it arbitrarily to size \(\min(n,\lfloor t+cj\rfloor)\). Its rank is at least \(j\), making it feasible. The case \(j=0\) ensures a nonempty maximization. ∎

The envelope is exact for the rank-accounting inequality, not for the set of histories actually visited by the algorithm, nor for optimal trees. If \(r_D(A)\le\rho|A|+B\) for every \(A\), where \(B\ge0\) and \(c\rho<1\), then
\[
Q\le\min\left(n,\left\lfloor\frac{t_K(\tau)+cB}{1-c\rho}\right\rfloor\right).
\tag{13}
\]
This affine-envelope bound permits exceptional constraints even when maximum density is one.

The two methods compose: for every fixed prefix \(S\), query \(S\) and apply Theorem 4 on \(D^S\), constructing all subtrees before the law is chosen. It follows that
\[
Q\le \min_{S\subseteq E}\big[|S|+H_c(D^S,t_K(\tau))\big].
\tag{14}
\]
Here the ground set in \(H_c(D^S,t)\) has size \(n-|S|\). Choosing \(S=\varnothing\) recovers Theorem 4; choosing \(S=S_L\) recovers or improves (11), since the residual rank is bounded by \(|A|/L\). This is a sufficient hybrid bound, not an efficient algorithm for optimizing over prefixes.

### 5.3. Variable quadratic weighted bounds for densities below one half

**Theorem 5 (quadratic modes).** For integer \(m\ge2\), set
\[
c_m=2+2/m,\qquad K_m=m/2 .
\tag{15}
\]
For \(d=2\), Theorems 1, 3 and 4 and (13)–(14) hold with \(c=c_m,\ K=K_m\).

*Proof.* Closure eliminates every nonzero residual word of weight at most two. The support geometry in §3.2 gives pairwise disjoint supports in each nonconstant fiber, all pairs except at most one singleton. For \(j\ge2\) members with all sizes two, (5) gives \(2j>c_m(j-1)\), i.e. \(j-1<m\), hence \(j\le m\) and reciprocal sum \(j/2\le m/2\). With one singleton, \(2j-1>c_m(j-1)\) gives \(j-1<m/2\). The reciprocal sum is \(1+(j-1)/2\le m/2\): for \(m=2\) no mixed nonsingleton is allowed; for \(m=3\) at most two members are allowed; for \(m\ge4\) use \(1+m/4\le m/2\). Isolated supports satisfy the same bound. Thus (6) gives \(K_m\), and (8)–(9) hold unchanged. Theorem 2 is independent of the mode, so the same prefix and profile arguments apply. ∎

For \(\mathcal I(2,4/105.42,2)\), the target round count simplifies to
\[
t_m(\tau)=\left\lceil105.42\left(\frac{m}{2\tau}-2\right)\right\rceil_+ .
\tag{16}
\]
The first few modes are:

| \(m\) | \(c_m\) | \(K_m\) | Required global density |
|---:|---:|---:|---:|
| 2 | 3 | 1 | \(\rho<1/3\) |
| 3 | 8/3 | 3/2 | \(\rho<3/8\) |
| 4 | 5/2 | 2 | \(\rho<2/5\) |
| 5 | 12/5 | 5/2 | \(\rho<5/12\) |
| General | \(2+2/m\) | \(m/2\) | \(\rho<m/(2m+2)\) |

Every \(\rho<1/2\) admits a mode: take an integer \(m\ge2\) with \(m>2\rho/(1-2\rho)\). For every \(L>2\) one may similarly choose \(m>2/(L-2)\) in (11). Minimize the **actual integer budget**, not merely \(K_m\), over admissible \(m\); the slack penalty also changes. For fixed positive slack and fixed \(m\), the bound scales as \(O(1/\tau)\). For \(d\ge3\) with Turturean's exponent \(5/2\), the fixed-mode numerator scales as \(O(d^{17/2}\tau^{-3/2})\) for fixed \(K=1\), before the slack, prefix and ceiling costs. These are sufficient-bound asymptotics, not sharp lower bounds.

The variable family extends the *weighted* fixed modes to the density range below \(1/2\). The original unweighted ASR already reached that density range; the result is not a new density threshold for unweighted ASR, and does not prove optimality at \(1/2\). Only the \(m=4\) fixed-mode theorem and its corresponding certified specialization have existing Lean receipts.

## 6. Applications and transfer

### 6.1. Exceptional coordinates and graph cycles

If \(D=\mathbb F_2^J\oplus D_0\) on disjoint coordinates, \(b=|J|\), and \(\rho(D_0)\le1/L\) with \(L>c\), the surplus is additive. On \(J\) it is \((L-1)|A\cap J|\), maximized uniquely by including all of \(J\); on the other coordinates the empty set maximizes the nonpositive surplus. Hence \(S_L=J\) and (11) gives \(b+\lfloor t_K/(1-c/L)\rfloor\), capped by \(n\). Global density equals one if \(b>0\). For fixed \(b\), degree, accuracy and slack, the bound is independent of dimension; for \(b=o(n)\) with the other parameters fixed it is sublinear. Dual dimension need not be bounded.

For a finite connected undirected loopless graph \(G\) with edge set \(E\), let \(C\) be its binary cycle space and \(D\) its cut space. A cut supported on \(A\) is determined by binary labels on the components of \(G-A\), modulo constant labels, so \(r_D(A)=k(G-A)-1\). If edge connectivity is at least \(\lambda\) and \(k(G-A)\ge2\), summing component boundaries gives \(\lambda k(G-A)\le2|A|\). Thus \(\rho(D)\le2/\lambda\). In particular, the six-edge case has \(\rho\le1/3\); this cut-density estimate and the quadratic query specialization are kernel-certified [9].

Suppose a connected graph consists of six-edge-connected components joined by \(b\) bridges, where contracting components produces a tree. Every bridge coordinate is zero on the linear cycle space, and component cycle spaces form a direct sum on the remaining edges. The dual is therefore a direct sum of bridge axes and component cut spaces. Apply the preceding exceptional-coordinate result at \(L=3,c=5/2\). The same tree works for all cycle-coset mixtures and has depth bounded by
\[
\min\big(n,\ b+6\lceil105.42(2/\tau-2)\rceil_+\big)
\ \le\ \min\big(n,\ b+6\lceil210.84/\tau\rceil\big).
\tag{17}
\]
This includes graphs of connectivity one when bridges occur. The bridge coordinates need not be zero for the unknown affine coset; they are queried, not assumed known.

On a uniform cycle law, no coordinate unit vector belongs to \(C\) for a loopless graph. Any conditional product component supported on \(C\) must then be a point mass: two values of a coordinate in a product support would produce codewords differing in that coordinate alone. Consequently the multivariate Wyner common information (product conditional components) equals \(\log_2|C|=|E|-|V|+1\) bits. For six-regular connected graphs this is \(2|E|/3+1\). Thus a global common-information *sufficient budget* can be extensive while ASR's sufficient query count is dimension-independent. This does not lower-bound all classical simulation algorithms or all possible query-local representations.

### 6.2. Bounded-loss proxies

Let \(T\) be any deterministic depth-\(Q\) tree with real leaves. Each nonempty leaf has a cylinder indicator that is the product of at most \(Q\) signed literals; repeated reads can be removed and inconsistent leaves vanish. If the leaf values are \(v_\ell\), then both \(T=\sum_\ell v_\ell 1_\ell\) and \(T^2=\sum_\ell v_\ell^2 1_\ell\) have Fourier degree at most \(Q\). The actual squared loss has degree
\[
\deg (f-T)^2\le k_0=\min(n,\max(2d,d+Q)).
\tag{18}
\]
In particular the bound is not \(2Q\) for the \(T^2\) term.

For laws \(P,P_0\) define the bounded low-degree discrepancy
\[
\Delta_k(P,P_0)=\sup_{\substack{0\le g\le1\ \text{on the cube}\\\deg g\le k}}
|\mathbb E_P g-\mathbb E_{P_0}g|.
\]
If the tree has risk at most \(\tau\) on a \(C\)-invariant proxy \(P_0\) and \(\Delta_{k_0}(P,P_0)\le\eta\), its risk on \(P\) is at most \(\tau+\eta\), since the loss belongs to this test class. No additional queries are required. In particular equality of all marginals through order \(k_0\) suffices with \(\eta=0\), and total variation distance at most \(\eta\) also suffices. The tree-loss-degree and fixed-mode bounded-discrepancy composition are kernel-certified [9]; applying the same loss argument to the new localized/profile trees is an author-side consequence.

A canonical proxy is \(P_0=P*\operatorname{Unif}(C)\) (addition in the binary group). Its character expectations equal those of \(P\) on \(D\) and vanish off \(D\). Writing \(H=(f-T)^2\), Fourier expansion gives the task-specific bound
\[
\mathbb E_P H\le\tau+
\sum_{\substack{\mathbf1_S\notin D\\|S|\le k_0}}
|\widehat H(S)|\,|\mathbb E_P\chi_S|.
\tag{19}
\]
The premise is at the degree of the actual loss, not merely \(2d\). A uniform individual moment error alone need not give a dimension-independent discrepancy bound. This elementary consequence of Fourier moments is not claimed as a standalone novel theorem. For pointwise error \(\varepsilon>0\), Markov's inequality gives \(P(|f-T|>\varepsilon)\le(\tau+\eta)/\varepsilon^2\).

## 7. Query-local representations and posterior stratification

Suppose an observed binary vector \(X\) is represented as \(\Phi(Z)\) for a latent binary vector \(Z\) of dimension \(N\), with \(\Phi:\mathbb F_2^N\to\mathbb F_2^n\) defined on the full latent cube. Assume each observed sign depends on at most \(b\) latent signs. Assume a fixed common support \(\Omega\subseteq\mathbb F_2^N\) for the allowed latent laws and, for each latent coordinate \(j\), a fixed original-bit recovery tree of depth at most \(r\) that returns \(Z_j\) on \(\Phi(Z)\) for every \(Z\in\Omega\). The recoveries are fixed independently of the law; their outputs outside the proxy support may be arbitrary bits.

By multilinearizing the substitution in the Fourier expansion, \(f\circ\Phi\) is bounded on the full latent cube with degree at most \(bd\). Use \(d'=\max(2,bd)\) and explicitly assume \(\mathcal I(d',a_{d'},\alpha')\) at this pulled-back degree, rather than reusing the old constants without justification. For latent laws invariant under \(C_Z\) and supported on \(\Omega\), apply §5 with dimension \(N\), the latent dual \(D_Z\), and the influence parameters for \(d'\). If its latent budget is \(q_Z\), simulate each latent query with its prescribed recovery tree. Caching repeated original reads gives an original-bit tree of depth at most \(\min(n,rq_Z)\); if the bound reaches \(n\), full observation and exact evaluation is also available. On the proxy support its output is precisely the latent tree's output (or the exact \(f\) in the full-read case). Thus squared risk is at most \(\tau\) on all the admitted proxy laws. A mismatch in total variation of at most \(\eta\) with the actual observed law adds at most \(\eta\) to squared risk. The observable-degree discrepancy of §6.2 may instead be used with the original compiled depth and observed degree \(d\).

This is a composition with the query-local interface of Paper I [8], not free latent access, not an assertion of efficient recovery, and not a claim that the representation is minimal. A fixed preliminary tree of depth \(h\) may select a leaf-specific code or representation. For each possible transcript, fix a valid subtree and specify a family of admissible conditional laws before choosing the actual law. If every positive-mass conditional law is in that family (or within the stated discrepancy from an allowed proxy), graft the subtrees. The combined depth is at most \(h+\max_\ell q_\ell\), capped by \(n\) using cached reads; risk is at most \(\sum_\ell P(\ell)(\tau_\ell+\eta_\ell)\). Uniformity across a class of laws requires the same transcript-to-subtree rule for the entire class. This is a concrete task-relative posterior observability construction, not a theorem about selecting a representation from an unknown law.

## 8. Discussion and limitations

The construction separates three costs: the uniform influence law controls primary rounds, residual code geometry controls repair charges, and a prefix or rank envelope controls exceptional structure. The filtration alone is not a query algorithm, and an influence inequality alone does not resolve conditional spectral collisions. Their composition is the candidate original contribution.

The fixed-mode ASR and weighted transfer results in [9] are the verified starting point. Papers I, II, V and VI motivate the distinction between global dependence, influence, fiber energy and staged potential, respectively. Papers III and IV concern different exact-recovery oracles and are boundary comparisons, not corollaries of this theorem. Paper VII's architecture motivates transcript-relative representations; §7 is one precise realization rather than a resolution of its broader conjectures. No earlier paper's certification is reassessed in this manuscript.

Open directions: sharper density-dependent weighted constants; efficient computation or approximate selection of prefixes and repairs; algorithmic access to a suitable source code or proxy; discrepancy estimates for concrete non-affine source families; extensions beyond binary characters. In particular (11)–(14) are upper bounds, not lower bounds on optimal decision trees, and (15) does not establish a sharp phase transition at density \(1/2\). No all-degree exponent-two influence theorem is proved here. The source code and polynomial may be computationally expensive to represent or optimize over.

## References

[1] S. Aaronson and A. Ambainis, “The Need for Structure in Quantum Speedups,” *Theory of Computing* 10(6), 133–166 (2014). https://theoryofcomputing.org/articles/v010a006/

[2] D. Turturean, “A proof of the Aaronson-Ambainis conjecture,” arXiv:2611.09773v1 (2026), Corollary 1.2. https://arxiv.org/abs/2611.09773v1

[3] G. Blanc, J. Docter, C. Strassle and L.-Y. Tan, “Proof of the Aaronson-Ambainis Conjecture: An Exposition,” arXiv:2611.11626 (2026). https://arxiv.org/abs/2611.11626

[4] T. Huffstutler, D. Miloschewsky and S. Podder, “A short proof of the Aaronson-Ambainis Conjecture via the completion framework,” arXiv:2611.12795 (2026). https://arxiv.org/abs/2611.12795

[5] A. D. Wyner, “The common information of two dependent random variables,” *IEEE Transactions on Information Theory* 21(2), 163–179 (1975). https://doi.org/10.1109/TIT.1975.1055346

[6] V. K. Wei, “Generalized Hamming weights for linear codes,” *IEEE Transactions on Information Theory* 37(5), 1412–1418 (1991). https://doi.org/10.1109/18.133259

[7] H. Randriambololona, “Harder–Narasimhan theory for linear codes (with an appendix on Riemann–Roch theory),” *Journal of Pure and Applied Algebra* (2019). https://doi.org/10.1016/j.jpaa.2018.10.006 ; https://arxiv.org/abs/1609.00738

[8] D. J. Wright, NIGHTFALL Papers I–VII (2026), research portfolio and public record: https://zenodo.org/communities/nightfall-research/ . For the specific finite-product quadratic normalization used here, see the finite theorem in https://github.com/d3lefts/d3lefts/pull/731 and [the quadratic proof note](../2026-11-infinite-product-q2/PROOF.md). Paper I's common-information simulation is archived at https://doi.org/10.5281/zenodo.24511398. The portfolio reference does not imply all seven manuscripts have been publicly released.

[9] NIGHTFALL, [Adaptive Spectral Restoration, v3 checkpoint](ADAPTIVE_SPECTRAL_RESTORATION_V3.md), 28 November 2026, including the parent and parallel weighted/corollary proof lineages and immutable receipts below.

## Appendix A. Certification, exact audit and revision history

### A.1. Verified dependency ledger

The certified v3 integration is merge commit [bb8aa837810a680462dbd4354eb605911782f23a](https://github.com/d3lefts/d3lefts/commit/bb8aa837810a680462dbd4354eb605911782f23a). The successful isolated proof receipts, rather than the status of exploratory branches, determine scope.

| Proof endpoint | Exact tested commit | Kernel receipt |
|---|---|---|
| Parent fixed-round and error-target theorem (PR #1250) | [60384a5](https://github.com/d3lefts/d3lefts/commit/60384a5cc3e11ee81d6de7960e32202ebae9c060) | [Run 46190372567](https://github.com/d3lefts/d3lefts/actions/runs/46190372567), [artifact 15281382226](https://github.com/d3lefts/d3lefts/actions/runs/46190372567/artifacts/15281382226) |
| Weighted fixed modes (PR #1252) | [1e59a1b](https://github.com/d3lefts/d3lefts/commit/1e59a1ba7c994b4d1bb66b7c1eb9f5cb099075d3) | [Run 46190568414](https://github.com/d3lefts/d3lefts/actions/runs/46190568414), [artifact 15281164744](https://github.com/d3lefts/d3lefts/actions/runs/46190568414/artifacts/15281164744) |
| Quadratic and transfer corollaries (PR #1252) | [21f6b97](https://github.com/d3lefts/d3lefts/commit/21f6b97969bc17604896a98109804b585bd316c8) | [Run 46191743603](https://github.com/d3lefts/d3lefts/actions/runs/46191743603), [artifact 15281757822](https://github.com/d3lefts/d3lefts/actions/runs/46191743603/artifacts/15281757822) |

Lean 4.36.0-rc2 (source b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), Mathlib 9d581dfff2e41de989072ea63abf3daf69311520. The audited weighted and corollary theorem declarations depend on the standard axioms propext, Classical.choice, Quot.sound. The weighted certification covers precisely the fixed modes (7) and the explicit influence-law hypothesis. The six corollary declarations are quadratic_density_error, cut_density_six, quadratic_cycle_error, tree_loss_degree, bounded_loss_transfer, and restoration_proxy_transfer.

The new v4/v4.1 endpoints — least and nested core, localized and initial-closure profile trees, general quadratic modes and grafting/composition — are **author-side proofs**, not covered merely by importing the v3 receipts. No independent human review or comprehensive priority clearance is claimed. The revision did not start a new Lean certification campaign or change the compiler.

### A.2. Exact finite audit

The independent implementation relative to the original construction enumerates all binary subspaces for \(0\le n\le5\), computes residual shortened ranks by explicit projection, checks least-core feasibility and inclusion against every feasible deletion, compares the two rank-profile formulas, checks the nesting of successive least cores, and constructs actual paid-closed quadratic spectral fibers. It uses Python integers and fractions only. For the abstract quadratic check it enumerates admissible singleton/pair patterns for \(2\le m\le1000\). This is an internal cross-check, not independent human review.

Run: python3 asr_v4_1_check.py (from this directory).

| Check family | Exact comparisons |
|---|---:|
| Binary codes enumerated (not included in total) | 465 |
| Residual rank identity | 96,793 |
| Core threshold, least deletion and weight characterization | 18,994 |
| Nested cores | 18,994 |
| Rank-profile envelope | 18,768 |
| Actual paid-closed nonconstant fibers | 39,518 |
| Abstract quadratic fiber patterns | 750,998 |
| **Total comparisons** | **944,065** |

Replay passed with no counterexamples on 28 November 2026. Checker SHA-256: 5127f89ccbb8f8c039515abf0af3d867281ba30d7440614f400effbfc91e74e7. Finite tests do not prove the general theorems. In particular they do not independently verify the analytic drift or the external influence input.

### A.3. Version history and credit

v4 (blob 337024ccf006a7d86a8411b75a1c3d27658bfa32) introduced the least core, rank-profile envelope and quadratic modes as a research checkpoint. v4.1 preserves those results, supplies a standalone common restoration proof, clarifies the source-oblivious history quantifiers and latent-degree hypothesis, adds nested-core and hybrid-envelope consequences, separates weighted versus unweighted density reach, and makes prior-art attribution and receipt scope explicit. Earlier source remains in Git history. Credit the NIGHTFALL parent and parallel weighted/corollary proof lineages [9]; this revision is an internal AI-assisted mathematical and editorial audit. No publication or submission has been performed.
