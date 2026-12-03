# NIGHTFALL — rank-ball generation, extraction and shadow information (v1.0, 2026-12-02)

Owner: Devin J. Wright. Author-side synthesis; separate non-author mathematical review, independent execution, and same-scope priority audit pending. No manuscript or compiler changes. No universal certificate–information duality claim.

## Contract and source reconciliation

Objective: reconcile the December 2 compositional theorem with earlier NIGHTFALL results and derive an exact common resource curve. Feasible model: finite binary vector space, explicit rank-one row menu, uniform secret/output, noiseless coherent phase oracle including identity sector, support-preserving moves, unrestricted computation. Budget: exact algebra, finite checks through L=4; stop for adversarial review rather than launch a large search. Prediction: rank-ball cardinality governs three costs; adverse controls: seed entropy vs mutual information, full recovery vs acceptance estimation, direct observable vs generated algebra, marginal support vs entropy, no dummy oracle. Significance criterion: a nonredundant joint identity or sharper quantitative bound; known constituent facts are not new. Repository snapshot 4f0936737ac5e3a1b3fab357e8ff4284743268a4 (nontruncated main tree, 3901 entries); targeted source and PR search, not an exhaustive all-branch audit.

Recovered source anchors at snapshot (paths under research/nightfall):
- structural_information/TENSOR_PAIR_FIBER_CLASSIFICATION_20261122.md, blob 99c25c9854c7482b9d28584327c0ee95df188999: exact rank-one/rank-two pair frequency classification, using Lovitz–Petrov splitting; supplies the all-L two-step rank-ball size below.
- structural_information/TENSOR_PRIMITIVE_PURE_FIBER_POLYNOMIAL_20261122.md, blob c003cd316573f96f4559dd0e54b9c77d509711a3: primitive decomposition counts for pure targets, not counts of all reachable frequencies at higher ranks.
- structural_information/GRAPH_CUT_PHASE_WYNER_IDENTITY_20261122.md, blob 025dab321c674e0dd4e9fd6ec992daa05113e909: raw-coordinate Wyner entropy for affine codes; no one-coordinate support edges.
- 2026-11-24-claude-tensor-wyner-synthesis/PROOF.md, blob 86e4e8e751280a0d042b0e3a9963111261dd4696: exact query-local representation obstruction br(1+C_W)>= (4/3)^L (its convention for C_W uses nats).
- robust-static-wyner-20261125/PROOF.md, blob 915e004cb58df8e19f1023df9da0525c9643a483: approximate static representation barrier; distinct from the seed/output mutual information below.
- geometry-before-coherence/manuscript/Geometry_Before_Coherence_v4.1.tex: line parity constraints define full support; intersecting code and exact pure/mixed-state reconstruction orders.
- all-tensor-query-circuit-deletion-20261125/CONNECTED_CLUSTER_V02.md and PR #1257: acceptance scalar estimation upper bound with fixed T; not full secret recovery.
- PR #977: named kernel-checked row-subspace intersection upper bound. PR #963 predecessor and #961/#1114 fiber results; don't promote paper-level formulas to Lean.
- observation-unification/MEASURE.md, blob 2e3ccd63f1e69548106fdfeacc17af75bceddb61; STATEMENT.md, blob c2110bd48e1f2aa60c86eceff12af6efec9b9df4; PR #1315: current source-defined observation calculus and shadow common information. General CI remains open in this recorded draft.
- 2026-11-task-distinction-engineering/quotient-observability/THEOREM_AND_PROOFS.md, blob 7a52628d19f07e4af98836013046d0cb838f0322: exact posterior quotient and scalar adaptive acquisition, in a separate additive-noise model.
- external-ingestions/2026-11-30_CSP_ASR_NULL_INTERFACE_RESTORATION.md, blob bb860cd48a1fd48cd12920cc4782b4e7f36fa4cc; external-ingestions/2026-11-30_CSP_OBSERVABILITY_GAIN_IDENTITY.md, blob a894fd66560c6a351f0fe1a026f1b28885c58196: complementary null-interface restoration and quantum Bayesian gain under explicit physical probe hypothesis. No gravity deduction from this finite code.
- external-ingestions/2026-11-30_AXIOM_ERH_SPECTRAL_TRANSFER.md, blob 1bb32246c66966a0e9f6e7157399f73cacae895e: spectral transfer and trace-cap bounds; not a direct rank-ball proof dependency.
- FLAGSHIP_UNIFICATION_20261202.md, current v1.1: compressed Weyl observable composition; center and overlap results.

External comparison checked via indexed scholarly source descriptions Dec 2: Zhandry, *Quantum Oracle Classification — The Case of Group Structure*, https://arxiv.org/abs/1510.08352; Copeland–Pommersheim, *Quantum query complexity of symmetric oracle problems*, https://doi.org/10.22331/q-2021-03-07-403 (2021), oracle interrogation by representation characters; Beals et al., https://arxiv.org/abs/quant-ph/9802049, polynomial method; van Dam, https://doi.org/10.1109/SFCS.1998.743486 (1998); Harremoës, *Maximum Entropy on Compact Groups*, https://www.mdpi.com/1099-4300/11/2/222 (2009), entropy and rate-distortion; *The multilinear forms Cayley graph and the eigenvalue method for tensor codes*, https://arxiv.org/abs/2607.03479 (2026). Not a full-text novelty review. The constituent interrogation, entropy, and rank-distance identities are classical or prior art; candidate contribution is their joint realization with the compressed observable filtration and shadow-information calibration.

## A. Exact three-way resource curve

Let V=(F2^2)^tensor L, r=2^L, M=2^r, R its 3^L nonzero pure tensors, D=R union {0}. The row oracle for uniform secret s in V* is O_s|a>=(-1)^s(a)|a> for a in D, including a known identity sector 0. B_t=tD, with B_0={0}, b_t=|B_t|. The fixed tensor basis identifies V and V*; minimum-support codeword translations correspond to R under this identification. Arbitrary codes need not have this coincidence of query and move generating sets.

Generation: allow an initial classical variable Z in V, and fresh local randomness, with final X uniform on V and X+Z in B_t with probability one. Count I(X;Z), not H(Z). The conditional support of X given Z=z lies in z+B_t, so I(X;Z)>=r-log2 b_t. Equality: choose Z uniform on V, E independent uniform on B_t, X=Z+E; follow a fixed shortest decomposition of E in at most t moves. Thus G_t=r-log2 b_t exactly. This construction uses H(Z)=r, not minimum seed entropy. For H(Z) the same lower bound holds, and covering by translates gives an additive O(log r) upper bound: choose at most min(M,ceil((M/b_t)(ln M+1))) centers, using the union bound for iid uniform centers; assign each target to a covering center deterministically, sample uniformly among assigned targets conditional on that seed. No equality for H(Z) asserted. Seed entropy zero is possible exactly once B_t=V.

Quantum extraction: purify arbitrary t-query strategies. The final pure state admits the expansion psi_s=sum_{u in B_t} (-1)^s(u) v_u with fixed vectors v_u. Each query adds one element of D to the Fourier support; fixed interleavings preserve it. The span of all final states has dimension <=b_t. If Pi is its projector, then for any guessing POVM E_s, average full-secret success <= M^-1 sum_s Tr(Pi E_s Pi)<=b_t/M. Attainment: prepare uniform superposition of u in B_t, coherently compute a fixed t-label padded decomposition of u, use t phase queries, uncompute the labels, Walsh transform the u-register. Probability of the correct s is b_t/M, for every s. Therefore P_t=b_t/M, including t=0. All offline computation/state preparation is free; this is query complexity, not runtime.

Composition: prior D proves dim L_d^(t)=M b_t for t>=1, d=2^L, whereas dim L_d^(0)=1. Consequently for t>=1,
    G_t = -log2 P_t = 2r-log2 dim L_d^(t).
The first equality holds also at zero. This is residual quantum guessing min-entropy, not von Neumann entropy or accessible Shannon information. Full classical secret recovery with q queries has optimal average success min(1,2^q/M): count leaves and attain with independent basis rows. Full recovery and scalar acceptance estimation differ. No contradiction with the all-order scalar simulation theorem.

Character task: for u in V, define chi_u(s)=(-1)^s(u), m=rank_F2(u). Exact deterministic original-row query cost is m, because a terminal transcript querying q<m rows has an affine posterior with chi_u balanced. Randomized bounded-error worst-case cost is also m (uniform average success exactly half below m). A T-query binary-output quantum algorithm has acceptance Fourier support in B_(2T); if 2T<m its correlation with chi_u vanishes, giving exactly half uniform success. Pairwise relative-phase queries compute the parity of two queried row labels at one query each, with zero padding for odd m. Hence exact and bounded-error quantum cost ceil(m/2). This is a standard parity-polynomial specialization, not a claim about arbitrary Boolean tasks.

## B. All-L two-step value from the 22 November theorem

Let n=3^L. The inherited pair classification gives n rank-one frequencies and
    N2 = n/2 * (n-1-2L) - (4n/3) * binom(L,2)
rank-two frequencies. The calculation is n*(2/3)*binom(L,2)+n*sum_{h>=3} 2^(h-1)*binom(L,h), simplified using the binomial theorem. Thus b_2=1+n+N2. Not an independent reproof of the Lovitz–Petrov input, and not a new pair classification. Supplies exact two-query full-secret probability, two-move information, and two-fold compositional dimension. The existing primitive-pure-fiber polynomial only counts decompositions into a fixed rank-one target, and cannot alone yield b_t for t>=3.

## C. Exact support and entropy reduction for shadow common information

Use the earlier definition C_W^(k)(nu)=inf{C_W(mu): mu and nu have equal marginals through order k}, with scalar-coordinate Wyner information, bits. Here nu is the uniform tensor-character source on C_L, with n=3^L physical coordinates. For k=0,1,2, the independent fair-bit cube matches the marginals, so C_W^(k)=0.

For 3<=k<=n the line parity checks are forced almost surely by marginal equality. The checks define the code, since values on binary basis labels determine all other values by replacing a local factor 2 by the sum of 0 and 1. Thus every admissible mu is supported on C_L. Since its minimum distance >=2, any product law supported there has singleton support. In every conditional-product decomposition the latent determines the whole output, so C_W(mu)=H(mu). Under the injective evaluation representation mu corresponds to a law pi on V*. Matching k-marginals is equivalent to vanishing E_pi chi_u for all nonzero u in B_k. This follows by expanding each binary marginal in its Fourier basis, in both directions.

Let j=floor(k/2). The characters indexed by B_j are orthonormal in L^2(pi): differences lie in B_(2j) subset B_k and vanish when distinct. Apply Bessel to the normalized indicator of an atom of probability p to get b_j p<=1. Consequently H(pi)>=log2 b_j. Conversely choose a random linear map A:V->F2^m for m=ceil(log2 b_k); each nonzero u in B_k lands at zero with probability 2^-m. Union bound is strictly <1, so choose one A with no nonzero B_k element in ker A. The uniform law on im(A*) has all required Fourier moments and entropy rank A<=m. The original uniform law also gives entropy r. Therefore
    log2 b_floor(k/2) <= C_W^(k) <= min(r,ceil(log2 b_k)).
These are bounds, not an exact entropy optimum formula. For k>=3, C_W^(k)=r iff B_k=V. Sufficiency: all nonzero Fourier moments vanish, so the only admissible law is uniform. Necessity: for u outside B_k, uniform on the hyperplane chi_u=1 satisfies all required moments and has entropy r-1. Hence saturation occurs at max(3,maximum tensor rank). This is a concrete calibration of the December 1 shadow definition; no proof of general CI completeness.

## D. Reproducible audit and limits

Executed the companion stdlib Python checker locally Dec 2, using direct coefficient expansion rather than the previous recursive tensor constructor. Exact cumulative ball sizes:
    L=1: [1,4]
    L=2: [1,10,16]
    L=3: [1,28,190,256]
    L=4: [1,82,2350,24094,61624,65512,65536]
Two-step counts match inherited formula. Exact Walsh integer sum check: 1104 output probability numerators through L=3 and t=0..3, including normalization and correct output probability. For L=4 the coefficient mask 27581 is absent from B_5 (rank six); hyperplane shadow negative control. Local source execution is not a non-author audit, theorem proof or Lean replay. No claim of running arbitrary quantum circuits. Reproduce: python3 research/nightfall/check_rank_ball_duality.py.

Next independent review: check information vs entropy distinction, oracle padding, query-purification span, support inference, character orthogonality, prior art overlap, and whether entropy bounds can be sharp on k-designs. Explore exact rank-ball asymptotics and covering entropy only after reviewing July Cayley graph paper in full. No automatic manuscript rewrite, publication, or compiler execution. General nonuniform law, arbitrary finite source, arbitrary local observable algebra, physical operation implementations, and unrestricted CI remain outside proved scope.
