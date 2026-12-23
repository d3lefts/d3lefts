# Nullity-filtered primitive projection and sharp all-degree tensor fibers

Research checkpoint v0.1 — 2026-11-30. Devin J. Wright / NIGHTFALL, AI-assisted derivation. Status: three new author-side mathematical statements (two independent mechanisms and their combined simulation theorem), exact finite tests, targeted prior-art screening. NOT independently refereed, Lean certified, or established worldwide priority. No publication or compiler changes.

## Discovery contract and exclusion baseline

Objective: improve the actual mathematics of our existing published/queued papers, not rank them again. Excluded baseline: papers/publications.json, papers/README.md, research/catalogue/CURRENT_FRONTIER.json, discovery graph v0.6, recent PR inventory, ASR v4.3, Tensor Character v2.1 and Shuffle v2.1 manuscripts. Latest tensor v2.1 Theorems 1–2, Lemma 9 and Corollary 11 are the immediate comparator. The earlier connected-cluster checkpoint #1257 is an older source, not the strongest manuscript. v2.1 has norm O_{q,d}(L^{max(d-2,0)}), multiplicity O_{q,d}(L^{2d-2}) generally and O_{q,d}(L^{d-1}) for d<=4, hence degree d>=5 query exponent 4d-6. New threshold: remove the entire depth norm penalty and improve general multiplicity to the sharp exponent d-1. Stop after analytic derivation, adverse finite tests and source archival; no duplicate Lean or manuscript certification.

External mechanism: Axiom Ramanujan–Petersson positive-multiplicity spectral isolation (#1286/#1287) and ERH exact shared-representation cancellation (#1289/#1290) suggest isolating a discrete spectrum of the operator that measures algebraic dependence, not borrowing their number-theory conclusions. ASR supplied rank/nullity accounting and the existing tensor proof supplied prefix rank locality. The following is a new algebraic operator and new rank-ordering argument, not an application of their external theorems as black boxes.

## Theorem A — dimension-free primitive-support projection

Let a_1,...,a_n be any binary vectors in a finite F2-vector space V, including repetitions/zeros if desired. Write sigma(S)=sum_{i in S} a_i and C={((-1)^{s(a_i)})_i:s in V*}, a sign subgroup. Work on real multilinear polynomials of degree <=d, norm on the FULL independent sign cube. For d=0 take G=I. For d>=1 define, with y uniform on C and coordinatewise products,

    A(P)(x)=E_y P(x+y),
    D(P)(x)=E_y P(x*(1+y)),
    H=A-D,
    G= product_{j=1}^d (I+H/(2^j-1)).

Evaluation off cube means the unique multilinear polynomial, not a Boolean oracle extension chosen ad hoc.

For every monomial x_S, let u(S)=|S|-rank{a_i:i in S}. Character orthogonality gives

    A x_S = sum_{T subseteq S: sigma(T)=sigma(S)} x_T,
    D x_S = 2^{u(S)} x_S,
    H x_S = (1-2^{u(S)})x_S
            + sum_{T proper subset S: sigma(T)=sigma(S)} x_T.

The count in D is the kernel cardinality of the binary linear map F2^S -> V. For a proper retained T, the nonempty deleted set Z=S\\T has zero XOR, so rank(S)<=rank(T)+rank(Z)<=rank(T)+|Z|-1. Hence u(T)<=u(S)-1. No tensor assumption.

Let V_j be the span of monomials with nullity <=j. H preserves V_j; I+H/(2^j-1) maps V_j into V_{j-1}, because its diagonal coefficient on layer j is zero and proper terms have strictly smaller nullity. Start with V_d and apply factors in descending j=d,...,1 (they commute as polynomials in H). The result belongs to V_0. Every primitive monomial is fixed by H=0, so G^2=G and its range is exactly the primitive-support space. Each factor preserves degree and acts on each monomial of current nullity <=j by a convex combination of valid retained supports: coefficients nonnegative, sum one. Thus the final support representatives are independent subsets of S with the same XOR. This is not the lexicographically first shortest selector of v2.1; it is a different linear projection, and need not choose minimum cardinality.

For x in C, replacing y by x*y (a measure-preserving bijection of C) makes A(P)(x)=D(P)(x). Therefore every factor preserves P restricted to C and G(P)|C=P|C pointwise. This also follows termwise. For a KNOWN affine coset z*C conjugate by sign multiplication z; do not claim one projection preserves every unknown coset simultaneously.

Norm: for any w in [-2,2]^n, the univariate p(t)=P(tw/2) has degree <=d and |p(t)|<=||P||_infty for |t|<=1 by multilinear convex interpolation. Chebyshev extremality gives |P(w)|<=T_d(2)||P||_infty. Both A and D evaluate inside [-2,2]^n, hence ||H||<=2T_d(2) on this degree space. Consequently

    ||G(P)||_infty <= W_d ||P||_infty,
    W_d = product_{j=1}^d [1+2T_d(2)/(2^j-1)] = exp(O(d^2)),

independent of n, rank, q, L. For distinct nonzero rows and d<=2, G=I and use W_d=1. W_d is a sufficient large constant, not sharp. The construction is valid for any finite binary-character source, not only pure tensors. No efficiency or polynomial-in-d bound asserted.

Adverse cases: zero and repeated rows allowed and tested; no inversion of a singular Gram matrix; signed source shifts only if known; global boundedness on independent cube is required; preservation on the source does not imply norm control by source-only sup; no claim about preservation of the quantum completely bounded polynomial norm.

## Theorem B — sharp primitive-fiber exponent at all degrees

Let q>=2 be fixed, L>=1, R any subset of distinct nonzero pure tensors in (F2^q)^{tensor L}, Q=2^q-1. For fixed d>=1 let K_d^R(L) be the largest number of independent supports A subset R, |A|<=d, with the same XOR. Then

    K_d^R(L) <= Bell(d+1) * sum_{j=0}^{min(L,d-1)} binom(L,j)
                           * sum_{u=0}^d binom(d Q^{2d-2},u).

For the full pure family and L>=d-1, K_d(L)>=binom(L,d-1), so K_d(L)=Theta_{q,d}(L^{d-1}) as L grows with q,d fixed. This sharpens the general exponent 2d-2 in v2.1 and extends its d<=4 result to ALL degrees.

Proof of new reference-anchored locality: consider a circuit E split into two nonempty parts B' and A' of sizes s,t. Let J be the sites varying across E and F the sites varying across B'. The prefix rank of E is nondecreasing as sites are appended. Moreover every varying site must strictly increase rank: if rank stays equal, tensoring a prefix basis with its next factors remains a basis; any row's expansion has nonzero coefficients only on basis rows with that row's next factor. This partitions the full rows into groups with direct-sum prefix spans (extended by identity on later factors), contradicting connectedness. This is the binary connected-prefix proof in v2.1 Lemma 4, related to Lovitz–Petrov splitting. It works in ANY site ordering.

Order all sites in F first. B' is independent since E is a circuit; B' has a common nonzero tail outside F, so its prefix tensors on F have rank s. At this point the prefix rank of E is at least s (when F empty, s=1 and initial rank is one). The final rank is s+t-1. Every site in J\\F strictly increases prefix rank, giving

    |J\\F| <= t-1.

No lower bound |F|>=s-1, rank-four exceptional argument, or shortest-reference assumption is needed. This is the missing inequality for all s.

For a nonzero representable frequency f choose ANY reference independent B with |B|<=d and XOR f. For each independent A with same XOR, partition A symmetric-difference B into disjoint minimal nonempty zero-XOR sets by greedy peeling. Each is a circuit and meets both A,B by independence. Denote parts B_i,A_i, with varying sites F_i,J_i as above. The B_i partition a subset of B; with one dummy marking unused members, at most Bell(d+1) patterns. For a fixed pattern F=union F_i is determined. Set H=(union J_i)\\F. The new lemma gives |H|<=sum_i(|A_i|-1)<=d-1 if circuits exist; the empty pattern covers A=B with H=empty. Also |union J_i|<=sum_i(|A_i|+|B_i|-2)<=2d-2 by the connected-prefix rank bound. Every row of A agrees off J=F union H with some row of B (same circuit, or shared row). Therefore at most d Q^{2d-2} possible rows for any feasible J. Counting choices of H and supports of at most d rows gives the stated upper bound, even if choices overcount. The zero frequency has only the empty independent support.

Lower construction: fix a pure target with factors all nonzero, choose d-1 distinct sites, and start with its singleton representation. At each chosen unused site split one existing row with local factor a into two rows with local factors b,c where b+c=a and b,c nonzero distinct (possible for q>=2). All other rows still have local factor a at this unused site. Linear independence is preserved: writing a=b+c, a relation in the new rows and unchanged rows implies, by coefficient comparison along independent b,c, that both split coefficients equal and give a relation in the old independent family. Thus all coefficients zero. XOR is preserved, and exactly the chosen sites vary at the end (each existing variation persists because split copies agree at all other sites). Distinct site sets yield distinct supports, proving the lower bound. This establishes sharp fiber multiplicity, NOT a lower bound on necessary classical query complexity.

## Theorem C — improved simulation and depth-free moment-shift penalty

For any finite binary-character source let K be the largest multiplicity of a frequency among independent supports of size <=d. For P globally bounded by 1 on the independent cube, set F=G(P), Gamma=2d^2 3^{d-1} W_d. By the existing v2.1 Lemma 10 (Filmus–Hatami–Keller–Lifshitz L1 influence and hypercontractivity), sum_i sqrt(I_i(F))<=Gamma, where I_i=sum_{S contains i} Fhat(S)^2. Choose J={i:sqrt(I_i)>=theta}, theta=r/(K Gamma) for target squared risk r>0 (constant F separately). Then |J|<=K Gamma^2/r and ambient Fourier tail sum_{S not subset J} Fhat(S)^2<=theta Gamma. Since G preserves source exactly and has primitive support, the uniform-secret loss of F_J, the independent-cube conditional expectation onto J, is at most K times this tail by character orthogonality and fiber Cauchy–Schwarz. Thus error <=r, with at most min(n,floor(K Gamma^2/r)) original-coordinate nonadaptive queries; use full-read fallback if needed. For r=eps^2 delta, Markov gives failure <=delta. No latent queries are free.

Apply B to full or restricted pure-tensor family:
    Q_C = O_{q,d}(L^{d-1}/(eps^2 delta)).
Physical coherent sign-oracle acceptance degree d<=2T, globally in [0,1], gives for EVERY fixed T>=1:
    Q_C = O_{q,T}(L^{2T-1}/(eps^2 delta)).
T=0 constant. Relative to the strongest v2.1 bounds, T=1:1->1, T=2:7->3, T=3:18->5, T=4:26->7, T=5:34->9, T=6:42->11. This is a strictly stronger sufficient exponent, not optimality or runtime. The exact norm constants may be large as T increases.

Moment-shift transfer: for P globally in [0,1], F_J has degree <=d and ambient norm <=W_d. Let Delta_{2d}(nu,mu)=sup |E_nu h-E_mu h| over polynomials h globally in [0,1] of degree <=2d. Then (P-F_J)^2/(1+W_d)^2 is an admissible test. Squared risk on arbitrary shifted law nu after clipping is at most
    r+(1+W_d)^2 Delta_{2d}(nu,mu).
The coefficient is independent of L, a strict quantitative improvement over v2.1 Corollary 11's O_{q,d}(L^{2 max(d-2,0)}). In particular for fixed q,d and target accuracy, the tolerated nonzero discrepancy need not shrink with L. Full read gives exact on every law. This is a robustness consequence of A, not a new discrepancy definition. All statements remain subject to ambient norm and uniform reference secret assumptions. Known affine shifts can be handled by conjugation; arbitrary unknown coset mixtures remain ASR's separate problem.

## Prior art search 2026-11-30, credit and novelty threshold

- Lovitz–Petrov, A generalization of Kruskal's theorem on tensor decomposition, https://arxiv.org/abs/2103.15633 (2023 journal), gives matroid splitting and connected circuit varying-site bound. The new reference-anchored proof is a refinement using site order, not a new splitting theorem; original attribution preserved. Lovitz 2018 https://arxiv.org/abs/1812.00264 also states circuit localization.
- Filmus–Hatami–Keller–Lifshitz, On the sum of L1 influences of bounded functions, https://arxiv.org/abs/1404.3396, provides the classical analytic terminal, not new.
- Aaronson–Ambainis https://theoryofcomputing.org/articles/v010a006/, Turturean https://arxiv.org/abs/2611.09773, Girish et al. https://arxiv.org/abs/2609.35327, Escudero Gutiérrez et al. https://arxiv.org/abs/2609.05201 and Bansal–Sinha–de Wolf https://doi.org/10.4230/LIPIcs.CCC.2022.28 were checked by abstract/search result or known manuscript comparison. These address uniform/product/slice or completely bounded models, not the same primitive projection plus depth-sharp binary pure-tensor multiplicity. No claim to solve an open quantum speedup conjecture.
- Targeted searches for binary code Fourier primitive-support extension, nullity projection, bounded-degree subgroup averaging and tensor decomposition multiplicity located standard character orthogonality, linear-code duality, Chebyshev, tensor splitting and finite-field rank-decomposition algorithms, but no exact equivalent of A, B or C. Searches are not exhaustive; mathematical operator interpolation and splitting components are classical. The novelty claim is the particular dimension-free projection and sharp fiber theorem, not their elementary ingredients. C is their new combined consequence, not a third independent mechanism.
- Main repo code search for nullity projection/primitive-support extension/reference varying sites/primitive multiplicity returned empty (index coverage uncertain). Latest manuscript v2.1 explicitly states depth penalties and a d<=4 restriction. Existing queued papers excluded; no claim to have compared every private draft.

## Exact finite checker and adverse controls

Run python3 research/nightfall/2026-11-30-nullity-projection/check.py (Python 3.13.5, seed 261130). Local rerun of the committed byte-identical script PASS:
    projection monomials 11600 stage checks 56700 direct evaluations 3450
    exhaustive small circuits 376 reference splits 9024 lower constructions 510
    PASS
Git blob aa29fb27e3fd8b407ea15dc6609b56f5c7722efb; SHA256 47beba78284a83517cb51832b9cad14636182ff75dfaae45fedce048bf05798f. Script compares exact combinatorial projection against direct averaged evaluations, checks nullity descent and convexity, exhausts small circuits and all proper reference splits, and verifies lower constructions through degree 9. An initial local script had one additional blank line; the byte-identical committed revision was rerun. These tests are author-side sanity checks, not non-author review. The proof checker is not a Lean kernel. The independent audit design is to rederive prefix-rank strictness, attack nullity filtration with zeros/repeats, and independently verify fiber counting and uniform-secret error terminal. No external or parallel-agent audit was performed during this session.

Status: provisional analytic proof, finite tests passed. Proposed independent review should compare both mechanisms directly against v2.1 and upstream literature. No supersession of an existing certified manuscript until the new manuscript and proof are reviewed. No proof receipt status change. No human or external collaborator contacted.
