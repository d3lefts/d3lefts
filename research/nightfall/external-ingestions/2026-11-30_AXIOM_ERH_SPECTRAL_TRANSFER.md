# Axiom ERH ingestion and NIGHTFALL spectral-transfer derivation v1.0

2026-11-30. Status: selected external-source inspection; author-side analytic deductions, finite computational checks; no independent referee, new Lean certificate, or novelty claim. Credit Axiom Math, Levent Alpöge and Claude for upstream determinant/Landau strategy; Hsu–Kakade–Zhang for subgaussian quadratic-form concentration; NIGHTFALL prior spectral-observability work for the scalar and adaptive framework.

## Source and verification boundary

- Report: https://hexagonmath.org/2611.01389v1 ; PDF https://hexagonmath.org/pdf/2611.01389v1 ; v1 2026-11-29, CC BY 4.0, 73 pages. Inspected introduction, theorem scope, strategy, selected final proof/factorization passages and Appendix A, not every proof.
- Formal source: https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301 ; pinned commit verified. README, main.lean, external.lean axiom declarations, lean-toolchain inspected. Lean 4.36.0; Mathlib and DedekindZetaZeroFree dependencies. No public workflow runs returned by Actions API at time of inspection; no independent kernel replay.
- Scope: pole-removed zeta for totally real and CM fields; norm-pulled Dirichlet twists for both; uniform-sign finite-order Hecke characters over totally real fields; embedding-independent conjugation extension. Mixed archimedean signature and arbitrary number fields not covered.
- Seven main declarations in namespace LiteratureERH: totallyReal_normTwist, totallyReal_poleRemovedZeta, totallyReal_uniformSign, cm_normTwist, cm_poleRemovedZeta, centralConj_normTwist, centralConj_poleRemovedZeta.
- External.averagedColmez (Yuan–Zhang), External.dasguptaKakde (odd-prime Brumer–Stark), External.dkswDyadicUnits (dyadic Brumer–Stark units) are explicit axioms. Upstream reports these three plus standard Lean axioms; not independently verified. Their source fidelity and adaptation are separate review gates. Do not insert into NIGHTFALL's original proof receipt index.

## Discovery contract

Objective: test whether exact cancellation and one-sided determinant control improve an existing NIGHTFALL proof, not merely archive an analogy. Target: remove logarithmic overhead from a structurally defined subclass of the Hilbert adaptive theorem. Baseline: https://github.com/d3lefts/d3lefts/blob/4392ae853f01f488582bd7342c89dabe1fecced9/research/nightfall/2026-11-universal-spectral-observability/PROOF_V1.md (blob e0cc8e30b768b7ae844f4dd4e5cc71b84435dd0f), step 2 Gaussian linearization and steps 3–4 posterior potential. Scalar premise c_* = sqrt(3/12500)/pi^6 is the baseline's stated analytic lift from PR #317; not re-certified here. Baseline N=ceil((40/3)U log(1+4U)), U=d^7 B^3 r^(3/2)/(c_* eta^(3/2)). Strongest comparison checked this session: Hsu–Kakade–Zhang, A tail inequality for quadratic forms of subgaussian random vectors (2012), https://arxiv.org/abs/1110.2842. No priority claim for the determinant concentration tool. Significant threshold: an asymptotic log removal on a nontrivial subclass without changing risk or degree assumptions; do not claim unrestricted log removal. Audit design: exact finite sign enumeration with PSD integer Gram matrices, diagonal/commuting controls, rank-one sign-family obstruction, posterior-persistence scope. Stop rule: prove the pointwise bound, give conditional adaptive corollary and counterexamples; do not launch Lean or reopen certified papers.

## Imported mechanism

Report §2.1, pp. 5–8: a common theta-lift determinant has arithmetic lower and archimedean upper bounds. Common leading terms cancel exactly; the residual inequality follows from nonnegative lattice-index and Hadamard defects. A suitable auxiliary twist and Landau's positivity principle then exclude off-line zeros. §6.4: loss of exact leading cancellation over general non-CM fields with complex embeddings prevents extending the method. This is not a proof of arbitrary GRH and no number-theoretic theorem is needed for the following transfer.

## 1. Trace-budget spectral-cap refinement

Let finite (or countable, summable) real symmetric PSD matrices A_i on R^r have s_i=tr A_i, m=sup s_i>0, p=sum s_i<infinity, b=sup ||A_i||op>0. Let epsilon be uniform independent Rademacher signs and X_i=epsilon^T A_i epsilon. For 0<t<1/(2b), Gaussian linearization using g~N(0,I) gives
    E exp(t X_i)= E_g E_epsilon exp(sqrt(2t) g^T A_i^(1/2) epsilon)
      <= E_g exp(t g^T A_i g)=det(I-2t A_i)^(-1/2).
The inequality uses cosh(x)<=exp(x^2/2). By convexity, -log(1-2t lambda) <= -(lambda/b)log(1-2tb) for 0<=lambda<=b. Set c=-log(1-2tb)/(2b). Then E exp(tX_i)<=exp(c s_i). The convex chord for exp implies E(exp(tX_i)-1)<= (s_i/m)(exp(cm)-1). Since X_i>=0, exp(t sup_i X_i)-1 <= sum_i(exp(tX_i)-1); for countable sets use monotone convergence. Jensen gives
    E sup_i X_i <= (1/t) log(1+(p/m)(exp(cm)-1)).
At t=1/(4b), this is
    E sup_i X_i <= 4b log(1+(p/m)(exp(m log(2)/(2b))-1))
      <= 2m log(2)+4b log(p/m).                         (T)
The last inequality uses q=p/m>=1, 1+q(e^u-1)<=qe^u. If b log(p/m)<=kappa m then E sup_i X_i<=(2log(2)+4kappa)m. Zero-family case gives 0 separately.

## 2. Exact cancellation / common diagonalization route

For ANY orthonormal basis let D_i=diag(A_i), O_i=A_i-D_i, E=sum_i ||O_i||_F^2. Then
    X_i=s_i+epsilon^T O_i epsilon,
    E_epsilon (epsilon^T O_i epsilon)^2=2||O_i||_F^2
by sign orthogonality (only identical unordered pairs survive). Pointwise
    sup_i X_i <= m + sqrt(sum_i (epsilon^T O_i epsilon)^2).
Jensen and summation give
    E_epsilon sup_i X_i <= m+sqrt(2E).                 (C)
Thus if E<=kappa^2 m^2/2, the expectation is at most (1+kappa)m. In particular any pairwise commuting family of real symmetric influence matrices is simultaneously orthogonally diagonalizable, so E=0 and X_i=s_i in that basis. No commutation with output covariance is necessary (see next section). Countable family in finite dimension: diagonalize one nonscalar matrix and use common invariant eigenspaces, recurse on dimension.

Certificate for near commuting: take any real symmetric H with simple eigenvalues and minimum pairwise gap g>0. In its orthonormal eigenbasis, [H,A_i]_jk=(h_j-h_k)(A_i)_jk, hence
    sum_i ||O_i||_F^2 <= g^(-2) sum_i ||[H,A_i]||_F^2.
Consequently sum_i ||[H,A_i]||_F^2 <= kappa^2 g^2 m^2/2 certifies the same (1+kappa) factor. For r=1 E=0 directly. Near commutation with a degenerate anchor does not certify small offdiagonals inside repeated eigenspaces. These are sufficient, not necessary conditions.

## 3. Link to scalar influence and posterior query budget

Let G be rank-r output, ||G||<=B, Hoeffding degree<=d on independent coordinates, and v=tr Cov(G). A_i=E[(G-E_iG) tensor (G-E_iG)] as in the baseline. Put k=c_* B^(-3)d^(-6)r^(-3/2). The baseline scalar inequality for h_epsilon=<epsilon,G> gives, in ANY orthonormal basis,
    sup_i X_i >= k (epsilon^T Cov(G) epsilon)^(5/2).
Take expectation; E_epsilon epsilon^T Cov(G) epsilon=v and Jensen gives E sup_i X_i>=k v^(5/2). This removes the need to diagonalize the output covariance, allowing the common influence eigenbasis even when Cov(G) does not commute. Combining (T) or (C), whenever the respective hypothesis holds with constant C0,
    m >= k v^(5/2)/C0.
C0=2log(2)+4kappa in (T), C0=1+kappa in (C), C0=1 for commuting family. Use the better available bound if multiple apply. This is a pointwise lower bound for influence, conditional only on the baseline scalar premise and structural condition.

Assume the same condition with uniform C0 for almost every posterior section reached by the greedy rule (including the initial section), on the chosen rank-r projection G. This is an additional hypothesis, not implied by initial commutativity. Let v_t,p_t,m_t be expected posterior variance, total trace influence, maximal trace influence. Greedy queries a maximizer of trace influence, not a basis-dependent rule; measurable eigenbasis selection is unnecessary. By Jensen m_t>=k v_t^(5/2)/C0. The exact ANOVA budget identity p_(t+1)=p_t-m_t and v_t<=p_t<=d v_t are the baseline's. For target eta>0 define
    Phi(z)=(C0/k) integral_0^z max(eta,s/d)^(-5/2) ds.
While v_t>eta, Phi(p_t)-Phi(p_(t+1))>=1, because max(eta,s/d)<=v_t on that segment. Integrating to infinity gives sup Phi=(5/3) C0 d/(k eta^(3/2))=(5/3) C0 U. Thus after at most ceil((5/3) C0 U) queries the projected expected variance is at most eta; original F risk <=tau_r+eta as in the baseline. In the commuting-posterior subclass the bound is ceil((5/3)U), versus ceil((40/3)U log(1+4U)) generally. This is an asymptotic upper-bound improvement on that subclass, not a minimax lower bound, not a new unrestricted cubic exponent-two result. If a structural condition fails at a posterior, the general baseline still applies; no claim of this improved global budget without uniform posterior persistence.

Nonvacuous example of posterior commuting subclass: G=(g_1(X_{S1}),...,g_r(X_{Sr})) in a fixed orthonormal basis, with disjoint coordinate blocks S_j and bounded low-degree scalar components. All influence matrices are supported in one output direction and remain diagonal on every posterior; each coordinate belongs to at most one block. Existing direct scalar allocation methods might already yield this subclass bound; independent novelty and stronger examples are open.

## 4. Adversarial limits, tests, and next experiment

- Exact obstruction to unconditional matrix-family logarithm removal: take A_s=ss^T/r for one representative of every antipodal pair of signs s in {-1,1}^r. m=b=1, p=2^(r-1), and sup_s epsilon^T A_s epsilon=r for each epsilon. Thus no universal E sup X_i<=C m independent of r for arbitrary PSD families. This is an obstruction to the matrix-only lemma, not a lower bound on NIGHTFALL query complexity.
- Diagonal matrices (including rank-one coordinate projectors): C has equality even when b=m and q is huge; spectral flatness is sufficient but not necessary.
- Exact finite test: 240 integer PSD families, enumerated every sign and verified (max(E max X_i-m,0))^2<=2E using fractions and the commutator comparison with H=diag(0,...,r-1). Separate numerical spectral-cap test: 800 families (r=1..8, seed 261101389), minimum normalized slack 0.3862943611198902, all passed; this is numerical testing, not certification. Exact sign-family obstruction checked r=2,4,8. Replay script included in this PR. These are author-side separate tests, not independent review.
- Next decisive experiment: inspect actual posterior influence matrices for our cubic selector and tensor-character examples, compute p/m,b/m and diagonal defect in candidate common bases; either exhibit a genuinely coupled posterior-persistent family or prove its obstruction. Do not claim flatness merely from low rank or tensor structure. Also check whether recent scalar Q2 exponent-two results already yield a stronger specialized bound. If none passes the uniform condition, keep pointwise certificate only.

## 5. Other concrete NIGHTFALL connections and limits

- Ramanujan–Petersson ingestion PR #1286: both use exact identities plus positivity, but that paper isolates dominant finite spectral roots via phase-matched power sums, whereas ERH uses arithmetic determinant defects and Landau transforms. A finite moment bound cannot be promoted to arbitrary analytic continuation. Combined graph: exact representation -> cancel shared main term -> nonnegative residual -> spectral exclusion -> scope test.
- Frangible prime-gap packet (blob edb1704c6088f428d921aacc361afd4c807a1f63): the new ERH does NOT establish the pair-of-primes assumption underlying Hardy–Littlewood/Dickson. Its rational Dirichlet special case can bound candidate first-endpoint prime counts in the finite CRT residue union, but not simultaneous endpoint primality. No change to existing exact counts or constant certificate; do not use GRH as a replacement for prime-pair conjectures.
- CSP curvature observability (blob d9385765d0aeab5f503ec6af65b8f1227ba07ff8): exact common-offset cancellation and spectral tomography already exemplify this operator. Physical admissibility and common reference hypotheses remain necessary; the ERH argument does not prove gravitational dynamics. Prioritize the concrete Hilbert bound instead of unproved physics analogies.
- Ingestion standard for subsequent external work: recover actual NIGHTFALL proof locations, isolate mechanism, state a falsifiable transfer or prove a concrete consequence, compare to existing baseline, test adverse examples, preserve limits and provenance. Do not create redundant certifications or change compiler infrastructure.
