# Common-information balance under homomorphic observations — 2026-12-03

Status: author-side theorem/proof and exact finite arithmetic checks; not independently reviewed, novelty not established, not Lean-certified. Kept separate from the locked manuscript. Related certified algebraic infrastructure: IntegralHolonomy, commit 61eec7caebf1da1c76b00956bc2301a25cadc5f5, run 47274833463, source SHA256 b34c8e8cd6b7d699980dd95cdfdc3d4475dbb2379d5bd3ef18fdb19897110e45. The receipt certifies only its nine named declarations, NOT this balance theorem.

## Statement

Let K be a finite subgroup of a product of finite abelian coordinate groups. Let pi be a fixed partition of the coordinates. For each block B let K_B be the subgroup of K supported in B and D be their internal direct sum. For the uniform law on K, define W_pi as the infimum of I(X;U) over latent variables U such that the blocks are mutually independent conditional on U. Then W_pi(K)=log2(|K|/|D|). This also holds on any translate of K.

Let h be a homomorphism to a finite abelian group, Y=h(X), K'=K intersect ker(h), C=X+D, and D'=direct sum_B (K_B intersect ker(h)). Let L be the kernel of the addition map from the external direct sum of h(K_B) onto h(D). Then

    W_pi(K) - W_pi(K') = I(C;Y) - log2 |L|.

Moreover D intersect ker(h) modulo D' is isomorphic to L. There is a short exact sequence

    0 -> L -> K'/D' -> ker(K/D -> h(K)/h(D)) -> 0,

where the map on the right is induced by h. All nonempty posterior fibers are translates of K'.

## Proof

For a conditional product law supported on K, any two of its possible values of a block differ by an element of K_B: hold all other blocks fixed at values in their conditional supports. Thus the support size of that block is at most |K_B|. The conditional joint entropy is at most sum_B log2 |K_B| = log2 |D|. Equality is attained by the latent coset X+D, because each uniform D-coset is a Cartesian product of uniform block cosets. Subtract from H(X)=log2|K|. Translations do not change the argument.

Apply the same formula to K', whose private subgroup is D'. By the first isomorphism theorem,
    |K|/|K'| = |h(K)|,
    |D|/|D'| = product_B |h(K_B)| = |h(D)| |L|.
Given C, Y is uniform on a translate of h(D). Therefore I(C;Y)=log2(|h(K)|/|h(D)|). Dividing the two cardinality equalities and taking logarithms proves the balance.

The map D intersect ker(h) -> L taking d=sum_B d_B to (h(d_B)) is surjective: lift each tuple and sum the lifts. Its kernel is D'. The image of K'/D' in K/D is precisely the indicated kernel: if h(k) belongs to h(D), subtract a suitable d in D to obtain a representative in K'. This proves the exact sequence.

## Sharp example and interpretation

For m independent uniform bits, singleton partition and parity observation, W_pi(K)=0, |L|=2^(m-1), and W_pi(K')=m-1. Thus one bit of observed information creates arbitrarily much posterior shared-generation cost. More generally, if h touches at most r blocks, |L| <= |h(K)|^(r-1) for r>=1, since the final image component is determined by the other r-1. The parity example attains the bound. A single-block query has L trivial. These statements concern a reoptimized posterior latent and do not contradict monotonicity of a fixed latent's residual information.

For an adaptive sequence of exact homomorphic observations selected from the transcript, each reachable posterior is a uniform subgroup coset. Apply the balance at each history and telescope expectations; the collision term accounts for new common information created along the observation path. Fixed partition throughout; no claim for arbitrary laws, arbitrary nonlinear queries, or unrestricted CI conjectures.

## Reproducible checks

Author-side exact enumeration used all subgroups of (Z/2)^4, (Z/3)^3, (Z/4)^2, (Z/6)^2, every scalar linear character coefficient vector and two fixed partitions (singletons, and first two coordinates grouped with the remainder singleton). Counts respectively 2144, 1512, 480, 2160; total 6296. Integer cardinalities and exact rational comparisons, not floating point logarithms. This does not establish the theorem by itself.

Next gate: independently review proof and prior art (group-characterizable entropy, conditional/multivariate Wyner common information, synergy/co-information); formalize the exact sequence and cardinality equality in Lean; then the entropy interpretation. No novelty or manuscript-level certification claimed.
