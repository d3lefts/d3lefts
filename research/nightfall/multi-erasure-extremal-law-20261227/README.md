# Multi-erasure extremal law: sharp core-size transitions

Independent research extension of Edition 23, Theorem 20 (the one-step price-certification ratio). Fixed-demand asymptotics, unit-cost distinct reports. 2026-12-27. This is a new mathematical extension, not a claim of worldwide priority or prizeworthiness.

**Later closure:** the previously open general fixed q<h case is now exact. See [complete exterior-algebra proof](../general-multi-erasure-extremal-law-20261227/README.md). The original results below are preserved as historical evidence.

## Statement

For a nonempty family of required rows on N labeled reports with each row of size at least h, let C_d be its minimum d-hit purchase size; H_d is the minimum cardinality of a row subfamily with the same C_d. Define R_N(q,h) as the maximum H_q/H_h over all such families, for fixed positive integers q<h. Write B_N=binom(N,floor(N/2)) and p(s,q)=2^{-s} sum_{i=q}^s binom(s,i).

**General bound:**

    limsup_{N→∞} (N/B_N) R_N(q,h) ≤ max_{q≤s<h} 2(h−s) p(s,q).

**Exact law for q=1:**

    R_N(1,h) = (1+o(1)) (B_N/N) max_{1≤s<h} 2(h−s)(1−2^{-s}).

The same equivalent holds imposing C_h=C_1+h−1. Thus the optimal common-core size itself changes with the damage jump. For h=2 the coefficient is 1, recovering Edition 23's q=1 single-step law. The coefficients at h=3,4,5,6,7,8 are 2,3,9/2,6,15/2,9. At h=5 the unique maximizing core has size two, beating the single-core coefficient h−1=4. The threshold between s and s+1 occurs at h=2^{s+1}+s−1 (tie), since the successive difference is 2^{-s}(h−s+1)−2. Maximizers are of order log h and the coefficient grows like 2h as h→∞; these are properties of the fixed-h constants, not a uniform-in-h theorem.

For arbitrary q<h there is also a constructive lower bound

    liminf_{N→∞} (N/B_N) R_N(q,h)
      ≥ 2^{-(q−1)} max_{1≤s≤h−q} 2(h−q+1−s)(1−2^{-s}).

It attains the upper bound for h=q+1 (Edition 23) and for q=1 (the new sharp multi-step law). No equality for all q,h claimed.

## Upper proof: multi-level core extraction

Write K=C_q−1 and let F be a smallest high-demand proof, with f=H_h. Let T be the K-subsets meeting every row in F at least q times. All prices finite. The elementary inequalities are

    H_q ≤ binom(N,K),  H_q ≤ f+|T|,  f ≥ C_h/h ≥(K+1)/h.

The first two follow by selecting one failing original row per relevant K-set; smaller purchases extend to size K, so a certificate excluding all K-sets excludes every cheaper one. The last holds because choosing h elements of each row of F yields a feasible high-demand purchase. Also C_h≥C_q+(h−q), by dropping h−q purchase labels.

Consider subsequences with ratio at least c B_N/N for some c>0; others cannot exceed a positive claimed leading constant. Binomial concentration forces K/N→1/2. Then f=O(N), H_q=Ω(B_N), and |T|/binom(N,K) is bounded below. In particular there is a uniform constant M with f≤MN on this sequence.

Fix 0<epsilon<1/8. Choose b sufficiently large (constant in N) so that all rows of size >b can get h hits with ≤2epsilon N labels. This follows by independent sampling at rate epsilon and repairing any deficient row by at most h additions; the expected cost is ≤epsilon N+h M N Pr(Bin(b,epsilon)<h), which is at most 2epsilon N for sufficiently large b. Call the remaining rows small.

We build D=o(N) and an integer s between 0 and h−1 with every small row meeting D at least s times. Begin D empty, s=0. At a stage, among small rows with exactly s hits in D choose a maximal collection of pairwise disjoint nonempty residuals E\D; let ell denote its size. Because h is fixed, along a subsequence each stage's ell/N either tends to zero or is bounded below. If ell=o(N), adjoin its union (size ≤b ell=o(N)); maximality adds at least one hit to every row with exactly s hits, and all other small rows already have s+1. Advance to s+1. If every stage were sublinear we would give all small rows h hits using o(N) labels, and together with the large-row purchase would contradict C_h≥K+1~N/2. Hence some stage s has ell=Ω(N), and D is still o(N).

At this stage every small row has ≥s hits in D, so one can finish it to h hits with at most h−s extra labels per row. Combine with the large-row purchase:

    C_h ≤ |D|+(h−s)f+2epsilon N
    f ≥ (1/2−2epsilon−o(1)) N/(h−s).

For the same stage we bound the surviving K-set density by p(s,q). Take independent Bernoulli sampling probability p_N=K/N+N^{-1/3}, which tends to 1/2 and is in (0,1) for large N. The event of passing F at q is increasing; conditioning on sample size and coupling by random order gives its Bernoulli probability at least the uniform K-set density times Pr(Bin(N,p_N)≥K)=1−o(1), by the mean gap N^(2/3) and variance O(N).

For the ell disjoint residuals let J_i=E_i∩D; all have size s. Conditional on the choice of bits inside D, if at least sqrt(ell) of these cores have fewer than q chosen labels, success demands at least one chosen label in every one of their pairwise disjoint residuals. Each residual has size at most b and is outside D. Conditional probability of success is at most (1−(1−p_N)^b)^{sqrt(ell)}=o(1). Otherwise at least ell−sqrt(ell) cores have at least q chosen bits. Markov's inequality on their satisfied fraction bounds the latter event by

    Pr(Bin(s,p_N)≥q)/(1−1/sqrt(ell)) = p(s,q)+o(1).

Thus |T|≤(p(s,q)+o(1)) binom(N,K); strictly positive surviving density forces s≥q. The two bounds combine with H_q≤f+|T| and binom(N,K)≤B_N to yield

    limsup (N/B_N) H_q/f ≤ max_{q≤s<h} (h−s)p(s,q)/(1/2−2epsilon).

The finite-stage subsequence argument applies to every putative larger limsup; epsilon was arbitrary and tends to zero after N→∞. This proves the general upper bound. The proof allows a sublinear, growing D and uses averaging over many different cores rather than assuming a single repeated core, the step required beyond the one-step theorem.

## Sharp lower: from one hit to h hits, preserving the smallest price jump

Fix core size s∈{1,...,h−1}, e=h−s and K=floor(N/2). For N sufficiently large, choose disjoint sets C,M on the N reports with |C|=s, |M|=K+e. Use the following family:

- small rows C∪P for every e-element subset P of M;
- dense row D_U=I\U for every K-element set U meeting C.

All rows have size at least h for large N. Every K-set missing C fails a small row (it cannot meet all e-subsets of M); every K-set meeting C fails its own dense row. Any K+1-set containing a core label passes all rows. Thus C_1=K+1.

At demand h each small row has exactly h labels and forces all of them. The union C∪M has K+h labels, and meets every dense row in at least h labels by cardinality. Hence C_h=K+h=C_1+h−1.

Each dense row D_U is indispensable in *every* proof of C_1: remove it and its complement U hits every other dense row (distinct K-sets) and every small row (U meets C). Therefore

    H_1 ≥ binom(N,K)−binom(N−s,K) ~ (1−2^{-s}) B_N.

For high-demand proof, choose ceil((K+e)/e) of the small rows whose petals cover M (partition into e-sets, pad remainder by prior labels). They force C∪M, so

    H_h ≤ ceil((K+e)/e) ~ N/(2e).

Taking the ratio gives 2(h−s)(1−2^{-s}) B_N/N. Maximize over s; the general upper proves equality of leading constants even under minimal price increase. All dense rows and small rows form an antichain for large N: a dense row omits a core label while small rows contain the entire core, and the dense rows are larger.

As in Edition 23's diagonal realization, any such antichain E of proper report rows can be realized by an observable sum_E Z_{I\E} on N qubits, and report i is the joint marginal omitting qubit i. The paired diagonal parity states give each row, and recovering each term by enough clean reports proves the scalar recovery requirement. Thus the asymptotic extremum is already realizable with diagonal separable states and does not assert a quantum advantage.

## Suspension lower for q>1

Add a new common set D of q−1 labels to every row of any family on n=N−q+1 reports. At shifted demand d+q−1, buying all D plus any optimal old d-hit purchase yields cost q−1+C_d. Conversely if t common labels are omitted, the old reports must provide d+t hits to every original row; a feasible such purchase has size at least C_d+t (drop t labels). Adding the remaining q−1−t common labels costs at least q−1+C_d. This works for every nonempty row subfamily; the empty subfamily cannot preserve any positive optimum. Thus the minimum optimum-preserving subfamily counts at both thresholds are unchanged. Apply the q=1 sharp law with h'=h−q+1 on n labels. Since B_n/B_N→2^{-(q−1)} and N/n→1, the general lower stated above follows, still with C_h−C_q=h−q.

## Reproducibility and priority scope

The independent [checker](check.py) verified 53 finite catalogues, exact C_1 and C_h by enumeration, 16,128 indispensable dense-row witnesses, upper high-proof subfamilies, 304 suspension identities across small literal row families, and exact coefficients/core transitions through h=20. These finite controls support the explicit lower construction; the upper bound is an analytical proof, not proved by sampling.

Caro–Tuza, [*An application of set-pair systems for multitransversals* (1989), Theorems 2–3](https://dml.cz/handle/10338.dmlcz/701791), establishes the classical critical-row bound and dense extremal construction with q−1 common labels. Edition 23's one-step theorem is the direct mathematical antecedent to this work. The genuinely additional assertion here concerns a fixed multi-step increase in demand from 1 to h, the exact optimized leading constant and its core-size phase transitions (and the general two-sided bounds). Targeted searches in multiple-transversal critical hypergraphs, optimum-preserving subfamilies and integer multicover identified close ingredients but no matched exact multi-demand ratio; not exhaustive priority clearance. No claim of fresh Lean certification or human review.

An independent analytical pass by a separate NIGHTFALL reasoning session found no substantive flaw in the upper/lower/suspension arguments. In particular it checked the two subfamily inequalities, the finite-stage subsequence choice, binomial conditioning, large-row sampling and repair, every dense row's indispensability, and preservation of the optimum for every nonempty subfamily under suspension. As noted above this is independent AI-assisted review, not human peer review.
