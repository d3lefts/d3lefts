# v1 integration after full PR-title screen — 2026-11-30

Scope: review before manuscript v1, not a publication or certification action. The GitHub all-state pulls listing sorted ascending, 100/page, yielded pages 1–11 each 100, page 12 97, page 13 empty: 1,197 PR titles, from #7 through #1296 inclusive (non-PR issue numbers absent). Title screening of every returned record by mathematical keyword, manual review of relevant titles, selected PR bodies and primary source files; NOT a full-content audit of all 1,197 PRs. No automatic rerun of Lean.

## Historical corrections (mandatory)

- #960/#961 one-query PSD/pair multiplicity; #1016 already gave rank-free O(L^3/(eps² delta)) at T=2 on the q=2 tensor subcube, author-side. #1038 independently checked primitive tuple and two-query path identities; #1112 and #1114 generalized the primitive four-fiber geometry. Paper V contains stronger specialized physical constants (and task/effect refinements). Do not advertise O(L^3) as first achieved in the new proof; compare to v2.1 as such, and cite the earlier T=2 bound. Preserve the sharper physical two-query constants as a separate method. #1002 already gives low-trace/low-rank two-query O(L) tensor depth. 
- #1228 FIVE_FRONTIERS.md §B already contains the recursive split-site lower construction, with pure-target Theta(L^{d-1}) for all fixed d. Theorem B's new upper bound is uniform over ALL representable frequencies, all fixed d, and restricted row sets, via reshaped splitting (Lovitz–Petrov priority). Credit #1228 for lower construction; the previous README must not imply new lower construction priority.
- #1229 PROOF.md established all-fixed-T tensor simulation with a worse sufficient depth exponent and a dimension-free bounded-arity source corollary via classical Bohnenblust–Hille. #1257/v2.1 subsequently improved the exponent; #1296 removes the depth norm loss. #1232 all-order physical Lean terminal (local archived receipts) is a different construction; do not claim new proof already compiled.
- #988 exact local moment conservation and #991/#992 moment/discrepancy risk transfer are the antecedents of the new depth-independent loss discrepancy. Cite and distinguish degree-d polynomial estimator from arbitrary depth-q tree. No generic log(1/delta) claim: #879/#881/#893/#904 preserve failed tail routes.

## Main new addition to v1: Hilbert-valued primitive projection and rank-sensitive nonadaptive observation

Let F on the independent sign cube be a Hilbert-valued polynomial of degree <=d, bounded in norm by B; interpret complex output as real Hilbert space. The scalar projection G from Theorem A acts coefficientwise, commutes with every continuous linear functional, and has the SAME operator norm W_d: take a supremum of unit-norm scalar functional evaluations and use the scalar bound. Degree, primitive support, idempotence and code agreement are unchanged. No claim of completely bounded norm in the noncommutative query-polynomial sense.

Uniform secret, binary character source, K=maximum independent support multiplicity up to d as in Theorem C. Let P_r project onto r leading eigenvectors of the covariance of F under the **source law**, not the independent cube. Let tau_r be its discarded covariance trace. Work with H=G(P_r F), rank at most r, ambient norm <=W_d B. For ambient Fourier coefficient h_S, set a_i^2=sum_{S contains i}||h_S||². Define D_d=2 d² 3^{d-1} (the existing scalar root influence bound), and a(r)=Gamma(r/2)/(sqrt(pi) Gamma((r+1)/2)) for integer r>=1. Recover spherical scalarization and top-q tail from the November 10 spectral-observability work (PRs #329/#330, research/nightfall/2026-11-spectral-observability/README.md blob e21b491f43d06d5175f9f80cdde67a3404edf7b4; Paper B is the distinct more general adaptive product-law theory).

For unit u uniformly on the sphere in R^r, apply scalar root influence bound to <u,H>. If A_i=sum_{S contains i} h_S h_S^T, then E_u sqrt(u^T A_i u)>=a(r) sqrt(tr A_i). Proof: normalize nonzero trace, diagonalize and use concavity of sqrt to bound sqrt(sum lambda_j u_j²) >= sum lambda_j |u_j| for eigenvalue weights summing to 1. Each E|u_j|=a(r); zero matrix trivial. Hence sum_i a_i <= Gamma_r=D_d W_d B/a(r).

Let J be the q coordinates with largest a_i (q positive, q<n; full read if q>=n). If t is next largest, sum_{i notin J} a_i²<=t(Gamma_r-q t)<=Gamma_r²/(4q). Ambient omitted Fourier energy of H_J <= this bound. On code, vector-valued Cauchy-Schwarz per frequency and Parseval give E_source||P_r F-H_J||²<=K Gamma_r²/(4q). Estimate F by H_J+(I-P_r)E_source F, which uses only the paid original rows J and a known constant. Orthogonality gives

    E_source||F-estimator||² <= tau_r + K D_d² W_d² B²/(4 a(r)² q).

Thus to achieve tau_r+eta choose at most min(n,ceil(K D_d² W_d² B²/(4 a(r)² eta))) original-coordinate nonadaptive queries. If r=0 use the source mean. If B=0 use zero. a(r)^(-2)=Theta(r); the estimate is O_d(r K B²/eta). On pure tensor rows this is O_{q_local,d}(r L^{d-1}B²/eta). No rank dependence beyond r in the bound, no product-law assumption on the observed rows, no posterior commutativity. This is the correlated-code transfer of our prior independent-product Hilbert observation method, not a new spherical inequality.

The same top-q inequality improves the displayed sufficient scalar constant in Theorem C by factor four (r=1, a(1)=1; use a ceiling and full-read fallback). It already appeared in earlier spectral-observability work; it is a recovered optimization, not independent novelty.

## Low-rank effect application (recommended v1 corollary)

Pure normalized initial state psi, fixed unitary gates, T>=1 binary-character queries, terminal positive contraction E. Let F(x)=sqrt(E) psi_final(x), a complex Hilbert-valued polynomial of degree <=T on the FULL independent sign cube and norm <=1. Acceptance probability f=||F||². For terminal effect rank m finite, real output dimension at most 2m; choose r equal to actual output dimension, so tau_r=0. For every x and any estimate g, with ||F(x)||<=1,

    | ||F(x)||² - min(1,||g||²) | <= 2 ||F(x)-g||.

This follows by reverse triangle inequality, clipping the scalar norm to [0,1], and the 2-Lipschitz square on [0,1]. Apply the vector result with d=T and eta=eps² delta/4; Markov yields

    Q_C <= min(n, ceil(K_T D_T² W_T²/(a(r)² eps² delta))).

Thus on fixed local-dimension tensor rows, for rank-m E:
    Q_C = O_{q_local,T}(m L^{T-1}/(eps² delta)).

For a pure state one can use E or I-E (complement acceptance) whichever has smaller finite rank. The general amplitude covariance tail version needs tau_r+eta<=eps² delta/4. For mixed states with finite input rank k, use Hilbert-Schmidt amplitude sqrt(E) U(x) sqrt(rho) of real dimension <=2mk, or state an explicit purification rank assumption. Do NOT silently retain rank m after arbitrary purification. This is acceptance probability estimation, not physical state reconstruction, efficient classical computation, or a joint polynomial-in-T guarantee. #1002 already proves T=2 low-trace special case, so claim the extension across all fixed orders and the degree-halving mechanism, not the T=2 exponent. T=1 finite rank effect has depth-independent bound. Retain rank-free scalar result for unrestricted E, and Paper V's sharper specialized constants. Finite trace variant: spectral cutoff eigenvalues >=eps/2 gives rank <=2 Tr(E)/eps, changes acceptance by at most eps/2 uniformly; with pure input yields O_{q_local,T}(Tr(E)L^{T-1}/(eps^3 delta)), bounded by full reads and rank-free alternative. Optional only; not necessary for v1.

## Additional compact applications, not independent headline results

- High dual distance: if no nonempty zero-XOR subset of <=2d rows, K_d=1, G=I on degree<=d. Immediate O_d(1/(eps² delta)) nonadaptive query bound under uniform code, even though global dependence may be large. No need for girth to exceed query count as in the earlier arbitrary-tree #1130 transfer. This is the classical low-degree junta/MSE moment matching mechanism (#988), not claimed novel. 
- #1228 §A online innovation compiler: for selected row set J, read a basis chosen FROM J of rank span(J), reconstruct dependent signs; no hidden linear query. Preserves polynomial estimator and moment-shift comparison only if reconstructed signs equal physical observed signs (uniform known code); for off-code shift retain actual J reads, or account for mismatch. Polynomial-cost task transcripts versus exponential static recoverable Wyner budgets from #1212/#1228. Keep as concise existing-result comparison, not reprove entire representation-obstruction paper.
- #977 sharp subspace evasion and #980 six-way secant recursion: useful next-stage adaptive quotient research, but individual row intersection bounds do not bound higher-order quotient fibers. No all-posterior multiplicity result yet. Do not fold speculative adaptive theorem into v1. ASR v4.3 similarly handles arbitrary coset mixtures via a distinct restoration method; the new projection conjugates by a KNOWN shift and does not preserve all unknown cosets simultaneously.

## Evidence and remaining work

Selected prior art: Filmus–Hatami–Keller–Lifshitz, https://arxiv.org/abs/1404.3396; independent-cube and slice junta literature, including https://doi.org/10.4230/LIPIcs.ITCS.2025.17. This targeted search did not clear the Hilbert application independently for worldwide priority; spherical scalarization is explicitly prior internal work. External priority assessment of principal Theorem A and Theorem B is in GLOBAL_PRIORITY_SCREEN_20261130.md and PRIOR_ART_ADDENDUM.md, with historical corrections above.

Author-side independent finite test implementation (recursive support reduction instead of product, source risk, orthogonal projection residual, clipped squared norm, top-q inequality) ran locally, 719 fiber-risk checks, 11,504 pointwise acceptance checks, 719 orthogonal tail checks and 10,263 rational top-q inequalities passed. First checker run exposed an empty sum / float division in its zero-rank endpoint, fixed by using Fraction in both orthogonal risk terms, not a mathematical counterexample. No independent external proof review, no Lean run, no proof status promotion. 

Recommendation: v1 main projection theorem, sharp all-order fibers, rank-free scalar query application, Hilbert rank-sensitive theorem and amplitude corollary, short robustness and comparison section. Do not append unrelated historical manuscripts, duplicate specialized proofs, or unresolved conjectures. No release performed.
