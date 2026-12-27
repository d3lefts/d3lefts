# Drifting-phase scalar sequential growth — v0.1 (2026-11-28)

Status: author-side proof, not independently reviewed or Lean certified. Objective: test the proposed finite-support obstruction and distinguish measure extension from geometric emergence. No repository or publication changes.

## Prior art
Surya and Zalel, *A Criterion for Covariance in Complex Sequential Growth Models*, arXiv:2003.11311v1 (2020), Corollary 3.6 and Claim 3.9, already establish extension for eventually collinear exponential tails. The following construction removes eventual collinearity and even convergence of the coupling phases. Priority for this stronger construction is not established. Claude's factorial-family result was supplied as a summary, not a manuscript; we do not certify it here.

## Proposition 1: winding phases and finite variation
Set theta(x)=log(log(x+e)) for x>=0 and t_k=exp(i theta(k)). Then t_0=1, all |t_k|=1, and the phases do not converge (theta grows unboundedly with increments tending to zero). Let K_j~Bin(j,1/2), m_j=E exp(i theta(K_j)), f_j=2^j m_j. Every m_j is nonzero. For j<16, 0<=theta(k)<=theta(15)<pi/2. For j>=16, P(K_j<j/4)<=4/j<=1/4 by Chebyshev. On K_j>=j/4 the phase differs from theta(j/2) by at most log(1+log 4)<1, since log(j+e)-log(j/4+e)<=log 4 and log(j/4+e)>=1. The rotated real part is therefore >=(3/4)(1/2)-1/4=1/8.

For j>=16, with L_j=1/((j/4+e)log(j/4+e)), the mean value theorem and Hoeffding give

1-|m_j| <= E[1-cos(theta(K_j)-theta(j/2))]
          <= L_j^2 j/8 + 2 exp(-j/8)
          = O(1/(j log^2 j)).

Consequently C=product_j |m_j|^{-1}<infinity. The standard parent-subset representation assigns amplitude t_|A|/f_j to each subset A of the j older vertices, and takes the transitive closure of the resulting forward DAG. Summing over subsets generating the same ideal yields the scalar sequential-growth transition. Under the independent uniform-subset reference Q, the finite-level density is Z_n=product_{j<n} exp(i theta(K_j))/m_j. It is a complex martingale, with deterministic |Z_n|<=C. Bounded martingale convergence gives Z_n->Z in L1 and a countably additive complex measure Z dQ; its pushforward is the desired causal-set measure mu. In fact |Z|=C Q-almost surely. On the poset space |mu|<=C Q_poset, and likewise for each finite-level cylinder distribution. The two-vertex chain has nonreal amplitude t_1/(1+t_1), so the measure is not a classical probability measure.

## Proposition 2: chain limit
For i<j in the reference DAG, each intermediate vertex provides an independent two-edge path with probability 1/4. Hence P(i not below j)<=(3/4)^(j-i-1). The mean incomparable-pair density is <= 8/(n-1) for n>=2, by a geometric sum. Since finite-level normalized variation is dominated by C Q_poset (its normalizing mass is >=1), its expected incomparable density is <=8C/(n-1). Thus comparable-pair density tends to one, not zero. This is a chain-density limit, not manifold emergence.

## Proposition 3: suffix classicalization for a summable parent-subset budget
General couplings t_k with nonzero f_j=sum binom(j,k)t_k; g_j=sum binom(j,k)|t_k|; R_j=g_j/|f_j|. Compare independent complex parent-subset amplitudes to probabilities q_j(A)=|t_|A||/g_j. The density z_j=(t_|A|/f_j)/q_j(A) on positive-probability subsets has E z_j=1, |z_j|=R_j. The product Z_{a,n} over a<=j<n has E|Z_{a,n}-1|^2=product R_j^2-1. Given a poset prefix, pushing the parent subsets to the final poset is a contraction in complex variation. Replacing complex suffix transitions with q_j therefore costs at most S_a D in variation norm, where S_a=||mu_a||_1 and D=sqrt(exp(2 sum_{j=a}^{n-1}log R_j)-1). The reference final complex law has prefix mu_a and positive conditional suffix transitions, hence absolute variation S_a and normalized variation with suffix law exactly the classical comparison suffix: paths between suffix vertices cannot pass through older vertices. The pointwise inequality ||u|-|v||<=|u-v| and normalization imply TV distance (half L1) between the complex normalized-variation suffix and the classical suffix is <=S_a D/S_n<=D, where S_n>=S_a by consistency. Under sum log R_j<infinity, this distance tends uniformly to zero as a->infinity, for every n>=a. This statement does not follow from mere extension on the poset space; the parent-subset summability condition is stronger.

## Limits and next test
We have not proved the factorial Laguerre classification, a full scalar no-go, or emergence of a Lorentzian manifold. The decisive next question is whether there is an extendible poset measure whose parent-subset budget diverges on macroscopic windows and whose induced 2+2 density remains positive. Proposition 3 excludes all summable-budget models from obtaining a nonclassical suffix law. Independent review should attack the phase bounds, subset-to-ideal mapping, normalization and suffix independence. No computational verification is asserted; these are analytic estimates.
