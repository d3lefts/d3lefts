# Connected-cluster reduction of tensor-character simulation (v0.2)

Date: 2026-11-29 Central. Research owner: Devin J. Wright.
Status: new author-side proof candidate, exact finite falsification replay; independent non-author proof review, Lean integration and global priority clearance pending. No publication or competitive-record claim.

## Contract and ancestry

Objective: reduce the dependence on quantum query count in the exponent of tensor depth, retaining actual original-coordinate, nonadaptive simulation for arbitrary subsets of binary pure-tensor rows. Fixed local dimension q>=2, tensor depth L>=1, distinct nonzero rows R in (F_2^q)^{tensor L}, uniform secret s in the dual space, x_a(s)=(-1)^{a(s)}. P is a real multilinear polynomial on the entire independent row cube, degree <=d and sup norm <=1. Acceptance polynomials have d<=2T. Neither a polynomial runtime nor polynomial-in-T simulation is claimed.

Predecessors: PROOF.md (blob e39a0dbfeb8058a1c75cefeeacd07d1c687423a3) and DEPENDENCY_REDUCTION.md (blob aa36a52d78e85b7b1ec6cf82abff0a1931cee5fc), PR #1229; Paper V / #1068; all-order physical full-label kernel receipt #1232 (distinct construction); robust representation lower bound #1228, PROOF.md blob 915e004cb58df8e19f1023df9da0525c9643a483; ASR v4.3 transfer mechanism #1253. The November 25 normalized-deletion bound has depth exponent E_old(d)=2d-2+2 sum_{h=d,d-3,...,h>=3}(h-2)2^h after the dependency-reduced root-influence terminal. Target: reduce this exponent substantially without weaker accuracy or source hypotheses. New mechanism: squarefree connected-cluster expansion, disjointness enforced by random coloring, signed stochastic local maps. Stop after written proof, independent exact finite algorithms for the algebraic identities, and source custody. Falsification is not theorem certification.

External comparison: Escudero Gutierrez, Saucedo and Palazuelos, arXiv:2609.05201 (abstract checked 2026-11-29), give the optimal root-influence constant for block-multilinear cb polynomials. Full HTML was inaccessible. Their result does not establish cb-norm stability under the deletion operators below. Lovitz--Petrov, DOI 10.1017/fms.2023.20, Corollary 21, is prior tensor-circuit localization; its elementary binary prefix-rank proof in the earlier addendum is extended below to connected restrictions. Defant--Mastylo--Perez Boolean BH and classical Markov/Bonami bounds are credited; the present terminal uses the latter, not a new hypercontractive inequality. Targeted searches for matroid independence polynomials, direct sums, connected cumulants and tensor-character circuit deletion found related classical algebra and matroid theory but no identified same-model query bound. This is NOT global priority clearance; do not claim novelty for Mobius inversion, cumulant algebra, stochastic kernels, coloring, or matroid connectivity themselves.

## 1. Main theorem

Put Q=2^q-1. Define e_h=0 for h<=2 and e_h=h-2+e_{h-3} for h>=3. Equivalently, h=3k+r with 0<=r<3 gives e_h=(3k^2+(2r-1)k)/2.

**Theorem A (connected-cluster extension).** There is an explicit W_h(q,L)=O_{q,h}(L^{e_h}) and a linear transformation of real degree<=h polynomials into polynomials G supported only on linearly independent row subsets, of degree <=h, such that G(x(s))=P(x(s)) for every secret and ||G||_infty<=W_h||P||_infty. Norms are on the full independent cube. This holds for every subset R, without needing closure under any local tensor operation.

**Theorem B (query terminal).** For d>=1 and epsilon,delta>0, deterministic nonadaptive original-coordinate queries suffice to approximate P(x(s)) with failure probability <=delta at absolute error epsilon, using at most

min(|R|, floor(K_d(L) [2d^2 3^{d-1} W_d(q,L)]^2/(epsilon^2 delta))),

where K_d(L)=max(1, sum_{j=0}^{min(L,2d-2)} binom(L,j) sum_{u=1}^d binom(d Q^j,u)). Thus for fixed q,d, the exponent of L in the explicit bound is

E_new(d)=2d-2+2e_d = d^2/3+O(d).

The d=0 case is constant. For quantum acceptance P, substitute d=2T. For T=2,3,4, the old depth exponents 70,538,3278 become 10,20,32. These are exponents of proved sufficient expressions under the predecessor and present proof respectively, not lower bounds or numerical runtime comparisons. Constants in q,d remain large.

## 2. Connected restrictions localize

For a finite row subset U of size u, its binary vector matroid is connected if u>1 and there is no nonempty proper A subset U with rank(A)+rank(U-A)=rank(U). Consider a connected U. Let r_j be the rank of the prefixes of length j, r_0=1. Then r_j>=r_{j-1}. Indeed, tensoring each vector of a prefix basis with its own nonzero next factor preserves independence, by applying the dual basis coefficient functionals.

If equality holds at j, the tensorized prefix basis spans all length-j prefixes. Write a given length-(j-1) prefix in that basis with coefficients c_b, and its tensorized prefix in the tensorized basis with coefficients d_b. Applying the dual functional gives c_b v_j=d_b v_{b,j}. Over F_2, nonzero factors force c_b=d_b, and nonzero coefficients require v_j=v_{b,j}. Hence the prefix basis splits into groups by the j-th local factor, and each prefix belongs to exactly the subspace of its own group. Projection onto any of these groups in the prefix span extends linearly to the ambient prefix space. Tensor this projection with the identity on the remaining sites. Applied to any full-row linear relation, it yields the subrelation in that group. If two or more groups occur, the full row spans split as a direct sum: any intersection of one group span with the other group spans is zero by the projection. This contradicts connectivity. Thus each varying site forces a strict increase in prefix rank. A connected set of more than one distinct nonzero row cannot be independent, since an independent set splits across every partition. Therefore
  #varying sites(U) <= rank(U)-1 <= u-2.
The argument covers circuits and connected sets with many intersecting circuits; no bound on the number of circuits is required.

For each exact varying-site set J of size <=u-2, partition R by all factors outside J. Each block has at most Q^{|J|} rows. Every such connected U lies in one block. Over F_2 the nonzero factor tuple of a pure tensor is unique.

## 3. A signed local-operator bound

Let A_B be real linear operators on sign functions of disjoint coordinate blocks B, extended by identity on other coordinates, satisfying A_B 1=0 and ||A_B||_{infty->infty}<=a. Then on degree<=h polynomials,
  ||sum_B A_B P||_infty <= 2 h^2 a ||P||_infty.
If a=0 the claim is immediate. Otherwise in each row of the value-coordinate matrix the positive and negative parts have common mass m<=a/2. Add the same nonnegative row of mass a/2-m to both parts and divide by a/2. This gives A_B=(a/2)(T_B^+-T_B^-), with T_B^+,T_B^- stochastic. For either sign, the product of ((1-t)I+t T_B) over disjoint blocks is stochastic for 0<=t<=1; at a fixed input its application to P is a polynomial of degree <=h in t, since each monomial meets at most h blocks and untouched blocks fix 1. Its derivative at zero is sum_B(T_B-I)P. Rescaled Markov bounds each derivative by 2h^2||P||. Subtract and multiply by a/2. No dependence on the number of blocks and no positive-entry lower bound are needed.

## 4. Squarefree logarithm and the primitive projector

For U subset R let i(U)=1 if independent, 0 otherwise. Set w(U)=sum_{V subset U}(-1)^{|U|-|V|} i(V). Then i(S)=sum_{U subset S} w(U). In the finite commutative squarefree algebra Q[z_a:a in R]/(z_a^2), write z_U=product_{a in U} z_a and W=sum_U w(U) z_U. Its constant coefficient is 1. Define ell(U) as the coefficient of z_U in log W (finite nilpotent series); ell(empty)=0. The identity W=exp(log W) gives
  w(U)=sum_{partitions pi of U} product_{B in pi} ell(B),
with empty partition weight 1. Equivalently use ordered, pairwise disjoint nonempty subsets and divide by k!.

Crucially, ell(U)=0 unless U is a connected restriction with |U|>=3. If U splits into a nonempty rank-additive partition A,B, independence factors for every subset of U, and therefore w(V)=w(V intersect A) w(V intersect B). Restrict W to U by setting the other indeterminates to zero; it factors as W_A W_B. In the commutative nilpotent algebra the logarithm of this product is the sum of the logarithms, which has no coefficient supported across the split. A singleton is independent and has w=0, hence ell=0. A pair of distinct nonzero binary rows is independent and splits. For 3<=u<=h, the crude uniform bound |ell(U)|<=M_h=2^h h^{h+1} follows from |w(V)|<=2^{|V|} and the log series: the number of ordered partitions into k blocks is <=k^u, and each product of coefficients is bounded by 2^u. These algebraic facts are independent of tensor structure.

For any U define M_U x_S=1_{U subset S} x_S. It is the product over a in U of the contractions (I-F_a)/2, with F_a the coordinate flip, hence is a sup-norm contraction. For connected U with ell(U)!=0, choose one circuit C(U) subset U by a fixed ordering. Let D_U=x_{C(U)} M_U; also a contraction. It deletes C(U) from every selected monomial and lowers degree by >=3. On the code x_C=1, so D_U P and M_U P agree there for all P.

The primitive projection Pi x_S=i(S)x_S equals sum_U w(U) M_U x_S. On degree<=h, the empty term is I, and its nonempty part is

  Pi-I = sum_{k=1}^{floor(h/3)} 1/k! sum_{(U_1,...,U_k) disjoint, sum |U_i|<=h} (product ell(U_i)) M_{U_1}...M_{U_k}.

All nonzero summands have connected restrictions of size>=3. Define the lower-degree correction R_h by the negative of this same sum with the first M_{U_1} replaced by D_{U_1}. Disjointness ensures the other selectors do not interfere with the deletion, even if the operator is applied first. On the tensor code R_h P=(I-Pi)P, and R_h has degree<=h-3. This is the exact replacement for the exponential-degree interpolation in the circuit-count operator.

## 5. Norm control using color separation

Fix size u between 3 and h and, optionally, a subset of rows allowed to participate. Group all connected U of that size by exact varying sites J and outside factors as in Section 2. For a single block the sum of ell(U) M_U, or of ell(U) D_U, has norm <=M_h binom(Q^{u-2},u) and kills constants. Section 3 bounds the sum over disjoint blocks for each J. Summing over J, either connected-cluster operator has norm on degree<=h bounded by

  A_{h,u}(L)=2h^2 M_h binom(Q^{u-2},u) sum_{j=0}^{min(L,u-2)} binom(L,j).

The same bound holds when restricting all U to one color class of any coloring of R.

For ordered sizes u_1,...,u_k with total v<=h, color each row independently and uniformly in {1,...,k}. For each i sum the connected operators of size u_i contained in color class i, including the ell weights. Multiply the k operators (using deletion in the first class for R_h). The color classes are disjoint, so the expansion automatically has disjoint supports. Each prescribed ordered disjoint tuple appears with probability k^{-v}; overlapping tuples never appear. Consequently its exact unrestricted disjoint-tuple sum equals k^v times the expected colored product. Norm bound: k^v product_i A_{h,u_i}(L), by successive application of the degree<=h bounds (none of the maps increases degree). This device handles disconnected restrictions without enumerating arbitrary distant tensor components in one giant local block.

Let
  B_h(L)=sum_{k=1}^{floor(h/3)} (1/k!) sum_{u_i>=3, sum u_i<=h} k^{sum u_i} product_i A_{h,u_i}(L).
Then ||Pi||<=1+B_h and ||R_h||<=B_h on degree<=h. Every product has L-exponent sum_i(u_i-2)=v-2k<=h-2. Therefore B_h=O_{q,h}(L^{h-2}).

Take W_0=W_1=W_2=1, and W_h=1+B_h+B_h W_{h-3}. Recursively define G_h(P)=Pi P+G_{h-3}(R_h P), using identity for h<=2. It has primitive support, agrees exactly with P on the code, and its sup norm is bounded by W_h||P||. This is a linear map; the circuit choices and color averaging depend only on the row family, not P or s. The recursion proves W_h=O_{q,h}(L^{e_h}), completing Theorem A.

## 6. Query terminal, with explicit inverse accuracy

For a nonzero frequency f choose a minimum-cardinality representation B of size <=d. It is independent. For any other independent A of size <=d with the same XOR, partition A symmetric-difference B into disjoint minimal zero-sum sets. Each meets both A and B (independence). Section 2 applied to each circuit bounds the union J of varying sites by |A symmetric-difference B|-2(number of circuits)<=2d-2, unless A=B, when J is empty. Each A row agrees outside J with some B row in its circuit; shared rows anchor themselves. Given J there are at most d Q^{|J|} possible rows for A. Sum over J and sizes of A to obtain K_d as in Theorem B. The zero frequency has only the empty independent representation. This is the earlier fiber argument #1228/#1229, not a new multiplicity theorem.

For G=G_d(P) write g_S for its Walsh coefficients and I_a=sum_{S containing a}g_S^2. The Markov/Bonami argument of DEPENDENCY_REDUCTION.md yields
  sum_a sqrt(I_a)<=H=2d^2 3^{d-1}||G||_infty.
For completeness, flipping any fixed coordinate subset independently with probability t gives a bounded degree<=d polynomial in t. The derivative at t=0 and Markov, applied to positive and negative flip differences separately, give sum_a E|partial_a G|<=2d^2||G||. The degree-(d-1) fourth-moment Bonami bound and two Cauchy--Schwarz inequalities imply ||partial_a G||_2<=3^{d-1}||partial_a G||_1. Parseval identifies the squared derivative norm with I_a.

Query all a for which sqrt(I_a)>=theta. The query count is <=H/theta and the omitted Walsh energy is <=theta H. The estimator G_J keeps only monomials supported on queried J. Under the uniform secret, different XOR frequencies are orthogonal, even when R spans a proper subspace. Aggregating omitted primitive supports by XOR and Cauchy--Schwarz gives
  E_uniform (P-G_J)^2 = E_uniform (G-G_J)^2 <= K_d theta H.
If H=0 the answer is constant. Otherwise choose theta=r/(K_d H) for any r>0; query bound <=floor(K_d H^2/r). If this bound exceeds |R|, simply read all rows and evaluate P. With r=epsilon^2 delta, Markov proves Theorem B. Every query is to a legal original row. For P in [0,1] clipping G_J decreases pointwise squared loss; for P in [-1,1] use the corresponding clipping interval. The quantum polynomial method supplies real acceptance degree<=2T and the global [0,1] bound for independent sign assignments using orthogonal oracle-label projectors. No claim of efficient preprocessing or variable-T polynomial runtime.

## 7. Distribution shift: degree stays at 2d, not d+Q

This corollary combines the ASR bounded-loss discrepancy method with the special polynomial estimator, rather than its general decision-tree loss. Let mu be the uniform tensor code law on the row cube, nu any law on that cube, including laws not supported on the code, and define Delta_k(nu,mu)=sup |E_nu f-E_mu f| over real degree<=k polynomials globally in [0,1]. Assume P globally in [0,1]. Before clipping, G_J is the uniform-cube conditional expectation of G onto queried coordinates, so ||G_J||_infty<=W_d and degree<=d. Thus (P-G_J)^2/(1+W_d)^2 is a globally [0,1] polynomial of degree<=2d. If E_mu(P-G_J)^2<=r, then the clipped estimator has
  E_nu(P-clip(G_J))^2 <= r+(1+W_d)^2 Delta_{2d}(nu,mu).
No free latent queries and no dependence of the discrepancy test degree on the number of queried coordinates. For target epsilon^2 delta, take r equal to that target minus the discrepancy penalty, if positive. The penalty can be large; no uniform robustness to arbitrary low-degree shifts at fixed discrepancy is claimed. With total variation eta, the alternative clipped loss estimate is r+eta, since loss is in [0,1]. If nu<=D mu pointwise, the risk is <=D r. These transfer steps are direct consequences of bounded loss and domination, not new probability inequalities.

## 8. Representation-vs-observation separation (retained predecessor result)

For q=2 and full row family, the binary code of character bits has length N=3^L, dimension k=2^L and minimum distance D=2^L: it is the tensor product of L copies of the [3,2,2] binary code. Rank follows from the standard basis tensor rows; minimum distance multiplies under tensor product (each nonzero slice has >=2^{L-1} nonzero entries and each corresponding length-three fiber >=2, and a tensor product of minimum-weight words attains equality).

Use the robust-static-Wyner theorem from #1228, with its precise hypotheses: X uniform on this code, latent Z coupled with X on finite product alphabets, deterministic encoder E with each output depending on at most b latent coordinates, deterministic decoder R_i of depth <=r reading original bits to recover each latent symbol, and joint success Pr[Hamming(E(Z),X)<=t and R(X)=Z]>=1-eta, t<=alpha D, alpha<1/2 and eta<1/2. For each latent coordinate i its encoder support count is s_i; heavy coordinates have s_i>=D-2t and number at most bN/(D-2t). Valid latent tuples map to unique codewords by the distance condition. Fix the heavy tuple; each remaining coordinate fiber is isolated, because changing one light coordinate cannot bridge the code minimum distance, and recovery requires the tuples to be identical if they decode the same X. Under any product component, the mass of an isolated set off its joint mode is at most its complement mass: decompose each marginal as a mixture of uniform initial segments of sorted probabilities, then a nonsingleton rectangle has at most half its points in an isolated set. Conditional on a general Wyner auxiliary, the common light-mode construction produces a list of at most 2^{r bN/(D-2t)} codewords capturing X with probability >=1-2eta. List entropy/data processing give
  C_W(Z) >= max(0,(1-2eta)(2^L-br(3/2)^L/(1-2alpha))-1)
in bits, and an explicit product-mixture component count >=(1-2eta) 2^{max(0,2^L-br(3/2)^L/(1-2alpha))}. Credit predecessor #1228 and the exact #1198/#1199/#1200/#1212 representation chain; this is a scoped imported result, not a new lower bound.

At fixed q=2,T,epsilon,delta and polynomial br, the observation upper bound of Theorem B is polynomial in L, while the information cost of this class of even approximately recoverable static representations is exponential in L. The joint event, locality, decoder-depth bound and distortion measured relative to minimum distance are essential. This is NOT a lower bound on actual query complexity, arbitrary task-sufficient compression, or runtime.

## 9. Evidence and independent attack plan

Exact test script check_cluster.py: seed 20261129, 45 row families. Direct GF(2) elimination; independent distinguished-block cumulant recurrence versus set-partition logarithm formula; zeta reconstruction; cluster exponential; deletion frequency and degree; recursively independent-supported extension; actual prefix rank growth and matroid connectivity; signed stochastic decomposition on rational matrices; exact color probabilities. Results: log_connected 12891, log_partition 12884, prefix_rank 678, mobius_selector 12936, cluster_exp 12936, deletion 12936, primitive_extension 12936, signed_kernel_rows 1050, color_assignments 79052. Zero failures. SHA256 ae8e269f720b2424ef525c69f4fceea0b6b542c6c64864313fc75e5b7921819e. Run python3 check_cluster.py; Python standard library only. These finite checks do not prove the analytic norm bound or universal theorem.

Adversarial review targets: (a) connected-prefix projection on every relation (not only circuits), (b) finite squarefree log and restriction multiplicativity, (c) exact colored disjoint-product identity including noncommuting maps and the one distinguished deletion, (d) signed stochastic Markov operator bound without number-of-blocks factor, (e) exponent recursion, (f) primitive frequency multiplicities for restricted row families, (g) clipped transfer on non-code laws, (h) actual static-representation assumptions and attribution. Exact source identities in the header distinguish the November 25 and new proof lineages. Lean obligations: squarefree convolution, connected locality, local norm bounds, colored product identity, recursion, fiber energy and actual original-row query estimator. Reuse previous certified fragments; do not recompile unrelated papers. The cb-norm transfer remains open: scalar degree and sup-norm bounds after circuit deletion do not themselves preserve block-multilinear cb norm. The new depth-exponent gain does not rely on such a transfer. No merge/publication authorization.
