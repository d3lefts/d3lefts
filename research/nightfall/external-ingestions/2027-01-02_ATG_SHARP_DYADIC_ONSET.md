# Sharp prime-power first rank-loss threshold in arithmetic tensor geometry

2027-01-02 · NIGHTFALL Research · Written theorem, independently reviewed and exact regression checked. Native Lean certification and global priority remain pending.

Predecessor: [Arithmetic tensor geometry, Theorem 2.1, p.6, pinned 0364b3e](https://cdn.jsdelivr.net/gh/openai/math@0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6). This extends the [earlier NIGHTFALL finite lattice rank intake](https://github.com/d3lefts/d3lefts/blob/755fc113862764fb4c6a2dd044030d991277847a/research/nightfall/external-ingestions/2027-01-02_ARITHMETIC_TENSOR_GEOMETRY_GUIDE.md). The original shared-label flattening decomposition is credited to the manuscript. The original arithmetic setting uses p=2.

## Theorem

Let p be a prime, b,q≥1 integers, d=p^b, and m=ceil(q/b). Let Y be a shared-label cut flattening whose r>0 crossing assignments give r diagonal all-ones blocks of equal shape a×c after deletion of inconsistent rows and columns and permutation. Let Y=Z+G+E with Z entrywise in d^(-1)Z, G entrywise divisible by p^q, and ordinary real error E.

Rank(Z) cannot drop below r when

    ||E||_F² / ||Y||_F² < min(m,d²)/(d² r).

The exact minimum squared relative ordinary error permitting rank(Z)<r is this threshold whenever (i) m≤d² and r≥m+1, or (ii) m≥d² and r≥1. In particular, the latter equality does not require r≥m+1. When m<d² and r<m+1, only the lower theorem is proved here.

## Proof

The supported active entries partition into ac disjoint identity-shaped r×r submatrices by taking the same internal row/column position in each crossing block. The total squared norm of Y is acr. By averaging, under the strict error inequality some such minor has squared ordinary error less than min(m,d²)/d². On this minor, write E=A/d with A integral, and N=||A||_F² an integer satisfying N<min(m,d²). Let t be the size of a largest matching in the nonzero-entry bipartite row/column support of A.

Write D=det(I−A/d). Since the operator norm of A/d is at most its Frobenius norm, which is less than 1, D is nonzero. Expand det(I−A/d−G) by the Leibniz formula and distributivity. Every term with at least one entry from G has p-adic valuation at least q−bt: its A entries lie in a row/column matching and hence number at most t. The valuation of any sum of such terms has that same lower bound (with zero allowed to have infinite valuation).

**Matching-sensitive valuation bound.**

    v_p(D) ≤ b(N−t).

To prove it, order the strongly connected components of the directed support graph of A topologically. A is block triangular, so D is the product of its diagonal-block determinants. For a nontrivial component C of size k≥2, write N_C=||A_C||_F². Every row has a nonzero internal off-diagonal entry, costing at least one unit of N_C, and |a_ii|≤a_ii² for integral a_ii. Consequently sum_i |a_ii| ≤ N_C−k. Hadamard's inequality, applied rowwise, and log(1+x)≤x for x>−1 give

    |det(dI−A_C)|
      ≤ d^k exp((N_C−k)/d + N_C/(2d²))
      < 2 d^(N_C)
      ≤ p d^(N_C).

For clarity, each squared row norm divided by d² is 1−2a_ii/d+sum_j a_ij²/d². The row norm is positive because dI−A_C is nonsingular. The strict bound uses N_C<d², exp(1/d)≤d for d≥2, and exp(1/2)<2. The determinant is a nonzero integer, so its p-adic valuation is at most bN_C (a nonzero integer divisible by p^(bN_C+1) has magnitude at least p d^N_C). Therefore v_p(det(I−A_C/d))≤b(N_C−k).

For a singleton with a nonzero loop a, |a|<d implies v_p(d−a)=v_p(a)<b, so v_p((d−a)/d)<0≤b(a²−1). A singleton with zero diagonal contributes zero valuation and zero internal energy.

Let K be the sum of sizes of all nontrivial components and nonzero-loop singletons, and N_out the sum of squared entries between components. Any matching contains at most K internal edges, and at most N_out intercomponent edges (since every nonzero entry is integral). Hence t≤K+N_out. Summing the component inequalities yields v_p(D)≤b(N−N_out−K)≤b(N−t).

Finally, N<m=ceil(q/b) implies q>bN. Hence q−bt>b(N−t)≥v_p(D). The terms containing G have strictly larger valuation than D, so they cannot cancel D. The selected minor of Z is invertible. This proves the claim for every p, b, q, r satisfying the stated hypotheses.

## Exact extremizers

If m≤d² and r≥m+1, let E have 1/d on the m consecutive superdiagonal entries of an (m+1)×(m+1) identity block, and let G=d^m on its closing entry (row m+1, column 1), zero elsewhere. G is divisible by p^q because bm≥q. The directed cycle product is one, so det(I−E−G)=0; the principal leading m×m minor is unit triangular. Rank drops exactly one. Extend by identity on the other crossing coordinates. Lift each scalar to a constant a×c block, which multiplies both squared norms by ac and preserves rank (the all-ones factor has rank one). The squared relative error is m/(d²r).

If m≥d², deleting one original all-ones crossing block with E equal to that block and G=0 costs exactly 1/r, decreases rank by one, and works for any r≥1.

The cutoff into two regimes is necessary: for example, b=1,p=2 and m>4, deleting one crossing block costs less than the m-edge cycle. The argument does not incorrectly require q≤4b, nor does it rely on det(I−E) being odd or nonintegral. In fact, for d=4 and A=[[-1,1],[-2,-2]], det(I−A/d)=2 despite squared ordinary error 10/16<1. The matching-sensitive valuation bound is the mechanism that handles such cases.

## Independent regression and scope

The initial q≤4b small-support proof was independently checked on 58,953 exact determinant cases. The refined dyadic SCC valuation inequality and noncancellation were independently tested on another 28,983 cases. A separate exact enumeration of all 2×2 matrices with entries in [-4,4] and all 3×3 matrices with entries in [-1,1], retaining N<d², checked the valuation inequality on 48,068 matrices for p=2, b=1,2,3, plus 34 explicit cyclic extremizers. The same enumeration checked 94,536 matrices for p=3,5 and b=1,2. All checks returned zero mismatches. Computational checks support the proof but do not replace it.

At r=10, b=1, p=2 and q=4, full cut rank is forced for squared relative error below 0.1 and rank 9 occurs exactly at 0.1. The earlier generic support bound guarantees full rank only below 0.025. This is an exact sharp finite result, not a claim to have proved the entire ATG nonlinear spectral price theorem. Downstream improvement to transfer Theorem 16.5 or Corollary 16.8, Lean formalization and global priority clearance remain separate tasks. No upstream submission was made.
