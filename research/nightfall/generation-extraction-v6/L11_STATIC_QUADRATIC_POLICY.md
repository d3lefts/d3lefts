# L11: a fixed paid policy under the root heat-bath gap

Status: new author-side argument. The paid-policy theorem below is not yet
a full Lean receipt. Unlike the variance–influence argument in DQ2 v4,
it does not repeatedly condition the source or assume a hereditary gap.

Let X take values in the binary spin cube, and assume the heat-bath Poincaré
inequality gamma Var(h) ≤ sum_i E Var(h | X_{-i}) for all h, with
0 < gamma ≤ 1. Let f be a degree-two multilinear polynomial bounded by B>0
on the full cube. Then for any eta>0 there is a deterministic observation
policy of squared risk at most eta using at most
min(N, ceil(288 B²/(gamma² eta))) actual coordinate reads. It can select
all queried coordinates before reading any value. The rule's hypotheses on
full support, conditional variance floor and response bound are not needed
for this argument. In the L11 target class the full-cube bound is already
available (and, with full support, is equivalent to the original bound).
The claim is a sufficient numerical charge; it does not compare the true
optimum against the optimal product-source observation cost.

## Argument

1. Write f(x)=c+aᵀx+q(x), with q(x)=xᵀHx/2 for a real symmetric
   zero-diagonal H. Multilinearity extends the B cap to [-1,1]^N by
   independent interpolation. The odd part gives ||a||₁≤B. The quadratic
   part q has oscillation ≤2B on the box, because c+q is its even part.
   Therefore for u,z in the box,
   uᵀHz=2[q((u+z)/2)-q((u-z)/2)] has magnitude ≤4B.
   In particular ||Hz||₁≤4B for every such z.

2. Put m=E X, Y=X−m, and A=a+Hm. Thus ||A||₁≤5B. For independent
   uniform Rademacher signs e_j and row i, let Z=(He)_i. Then
   E Z²=||H_i||₂² and E Z⁴≤3||H_i||₂⁴ by expansion (all monomials with any
   odd exponent average to zero). Hölder gives
   E|Z|≥(E Z²)^{3/2}/(E Z⁴)^{1/2} ≥ ||H_i||₂/√3, with zero row trivial.
   Expectation of ||He||₁≤4B shows sum_i ||H_i||₂≤4√3 B.
   The target-dependent static weights g_i=|A_i|+||H_i||₂ therefore sum
   to at most (5+4√3)B ≤12B.

3. For every linear form uᵀY, its conditional variance at coordinate i
   is u_i² Var(X_i | X_{-i})≤u_i². Poincaré gives
   E (uᵀY)²≤||u||₂²/gamma. For a centered-coordinate quadratic remainder
   r=dᵀY+YᵀKY/2, with K symmetric zero-diagonal, its conditional variance
   at i is bounded by the squared slope (d_i+Σ_j K_ij Y_j)². Using the
   linear bound and E Y=0 gives
   Var(r)≤gamma⁻¹ sum_i d_i²+gamma⁻² sum_i ||K_i||₂².

4. Use threshold t=gamma² eta/(24B) and retain U={i:g_i>t}. There are at
   most (12B)/t=288 B²/(gamma² eta) retained coordinates. Let f_U retain
   the constant and exactly those centered linear and pair terms of f
   supported in U. The discarded coefficient-square mass, counting each
   unordered pair once, is at most Σ_{i∉U}(A_i²+||H_i||₂²)≤Σ_{i∉U}g_i²:
   each omitted pair has one or two endpoints outside U. This last sum
   is at most t Σ_i g_i ≤ gamma² eta/2. Apply Step 3 to r=f−f_U,
   noting the pair mass contributes twice to the row-square sum and
   gamma≤1. Thus Var(r)≤eta. Read U, output f_U(X_U)+E r, and, for
   [0,1]-valued f, clip to [0,1] if desired. The exact MSE before clipping
   is Var(r). If the full cube has fewer coordinates, reading all is exact.

This uses only the root law's gap and only paid original coordinates.
The rule is target-blind in its charge, not in its supplied policy, as
required for ObservationCostAt. At degree two this is the usual numerical
product-rate scale B²/eta, multiplied by O(gamma⁻²). Before admitting the
literal L11 rule, bind the numeric normalization of the note's “product Q2
cost” to its actual fixed ceiling, rather than interpreting that phrase as
the actual minimal product-source depth. Remaining kernel work: the box
and matrix bound, Rademacher row moment estimate, Poincaré variance adapter,
and original-tree truncation. The threshold and exact tail budgets are
isolated for focused replay.
