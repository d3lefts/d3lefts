# One record relation and the sharp three-report threshold

**NIGHTFALL Research · Synthesis 21.1 · 27 December 2026**

This note contains the full derivation behind pages 4 and 19–22. The proposal connects both grid scores in one family with fixed observations and damage rules. It is an AI-assisted working result, supported by the attached backchecks and pending outside review.

## 1. Risk and price describe one feasible set

An input $x$ determines exact reports $D_i(x)$ for labels in a fixed menu $U$. The buyer must predict a bounded real score $F(x)$, with arbitrary decoding and absolute loss. Up to $s$ reports can disappear at announced positions and up to $t$ remaining reports can be replaced arbitrarily. Put $q=1+s+2t$ and let $d_U$ count unequal labels. Then
$$
 r_q(U,F)=\frac12\sup_{d_U(x,y)<q}|F(x)-F(y)|,\qquad
 C_q(\mathcal F,b)=\min_U\left\{c(U):\sup_{F\in\mathcal F}r_q(U,F)\le b\right\}.
$$
The minimum over the empty set is infinity. Two inputs admit one common received word exactly when their unequal labels fit into the erasures plus two error patterns. For any one received word all compatible scores therefore lie in a real interval of width at most twice the displayed risk, and its midpoint attains the bound. When a member of $\mathcal F$ is announced after purchase, its decoder may be chosen after the announcement. This proves both formulas. For a specified output observable under a channel, take its pullback under the adjoint channel. A menu selected before the channel is known must satisfy the same inequality for the corresponding family of pullbacks. At zero tolerance on a linear input space this relation has the filtration description in proofs.md.

## 2. A single observable family

Take $k\ge1$ disjoint grids of nine qubits. Each label buys the **full joint density matrix** on the union of one allowed region on each grid. Region eligibility and the one-grid operators are as on page 10. There is no independence assumption on the joint input. Prices count distinct labels. The input dimension, the number of matrix entries and the number of laboratory copies are not being priced.

For rectangle supports $R$ and permutation-complement supports $B$, put
$$
 D=\sum_B X_B,\quad T=D/6,\quad L=(I+\sum_R X_R)/18,\quad
 S_k=(9/5)^{k-1}L^{\otimes k},\qquad F_\lambda=(1-\lambda)S_k+\lambda T^{\otimes k},\quad 0\le\lambda\le1.
$$
Here an observable denotes the score given by its expectation. We chose the normalization $\|S_k\|=5/9$ for every $k$. At $\lambda=0$ exact recovery is equivalent to that of $L^{\otimes k}$. At $\lambda=1$ the score is the product observable formed directly from the original target. Its expectation need not factor.

For $q=1$ the optimal error with the full menu is $4\lambda/9$. At that error the optimal number of reports for $k\ge2$ equals three if and only if $\lambda\ge2/7$. Every Cartesian purchase attaining this error needs at least $3^k$ labels and that many always suffice. A Cartesian purchase buys all combinations of separately chosen menus. For $k=1$ three labels suffice for every weight.

## 3. The common lower bound

In an $X$ eigenconfiguration, each strip made of two full rows or two full columns contains three rectangles. Their signs multiply to one. Call a strip active if exactly two signs are negative. For either orientation one has the following table.

| Type | Count | $T$ | $L$ | Active strips |
|---|---:|---:|---:|---:|
| A | 32 | 1 | 5/9 | 0 |
| B | 288 | −1/3 | 1/9 | 2 |
| C | 192 | 1/3 | −1/9 | 3 |

For a short enumeration proof, multiply cell signs by row and column signs. All rectangle and permutation-complement products are unchanged since every involved row and column has even occupancy. There is a unique representative with first row and column positive and four free signs. Each of the 16 representatives has 32 preimages. Reducing the four free bits gives a binary two-by-two matrix. The zero, rank-one and rank-two cases have counts 1, 9, 6. Indeed the rectangles correspond to all pairs of nonzero vectors in the two-dimensional left and right spaces, and their signs are the additive characters of the associated bilinear form. The sums are 9, 1 and −3. The rectangle and permutation-complement supports together are exactly the fifteen nonzero even-row, even-column masks. Character orthogonality gives total sum 15 at zero and −1 otherwise. This proves the two score columns. The negative rectangle count divided by two gives the last column.

With at most one non-A factor, $S_k$ has that factor's one-grid $L$ value (or $5/9$ for all A). With two or more, $|S_k|\le1/45$ and $|T^{\otimes k}|\le1/9$. Thus the estimator $S_k$ itself attains error at most $4\lambda/9$. All its terms are available by buying all combinations of three covering strips per grid. The pointwise bound holds on arbitrary density matrices by simultaneous diagonalization.

For traceless nonzero Hermitian $K$ on one grid use the states
$$
 \rho_\pm=(|K|\pm K)/\operatorname{tr}|K|
$$
and fix every other grid at the all-positive sign state. With $K=D$, every allowed partial trace of $K$ vanishes and the half-gaps for $S_k,T^{\otimes k}$ are $0,4/9$. Hence the full-menu error. For any chosen rectangle $R$, use $K=D+X_R$. Its partial trace vanishes wherever $R$ is absent. The half-gaps are $4/153,8/17$, respectively. For example, normalized traces of $|D|,|D+X_R|$ are $9/4,17/8$ by sign summation. The normalized pairing of $D+X_R$ with $L$ is $1/18$ and with $T$ it is 1 by orthogonality. The resulting half-gap is exactly
$$
 (1-\lambda)\frac4{153}+\lambda\frac8{17}=\frac{4\lambda}{9}+\frac4{153}.
$$
Consequently each rectangle in each grid must occur in at least $q$ purchased labels to reach the optimal error. Each label sees at most three rectangles per grid. Three labels at $q=1$ therefore force in each grid three parallel strips, optionally each enlarged by a single cell. This follows from the classification on page 15 or the exhaustive enumeration of triples. Any Cartesian purchase has to contain three or more local choices in every grid. These conclusions hold even for nonlinear decoders.

## 4. A common three-report decoder

Match three parallel strips in each grid to three labels in any order. For a joint sign configuration let $m_j$ be the number of grids active at label $j$. Use
$$
 9G=5-2\sum_{j=1}^3{\bf1}_{m_j>0}+\frac27\sum_{j=1}^3{\bf1}_{m_j=2}.
$$
Each summand is observable on one joint report. The buyer sums its expectation, without needing a sampled joint outcome across different labels. Ignore extra cells.

With zero or one non-A grid, $G=S_k$. With two non-A grids, the following are the scaled values at $\lambda=2/7$.

| Pair | $9G$ | $9F_{2/7}$ |
|---|---:|---:|
| BB, same inactive label | 11/7 | 3/7 |
| BB, distinct inactive labels | −5/7 | 3/7 |
| BC | −3/7 | −3/7 |
| CC | −1/7 | 3/7 |

The largest scaled error is $8/7$. With at least three non-A grids, either every label is active somewhere, giving $-1\le 9G\le-1/7$, or one label is always inactive and both others are active in every non-A grid, giving $9G=1$. Moreover
$$
 |9F_{2/7}|\le \frac{2}{21}+\frac1{35}<\frac17 .
$$
At $\lambda=1$, whenever at least two factors are outside A, $|9G|\le11/7$ and $|9F_1|\le1$. Hence the scaled error is at most $4\lambda$ at both endpoints of $[2/7,1]$. Affinity yields the entire interval. All operators used are diagonal in the joint $X$ basis, so the proof covers arbitrary entangled states.

## 5. An explicit lower witness for every three-label design

For $k\ge2$ it remains to rule out three labels below the crossing. By the preceding lower bound we need consider only the parallel triples, with arbitrary orientations, label permutations and optional extra sites.

Transpose grids independently as needed. Create a random configuration A by drawing independent uniform signs for each row and each column and taking their products. For $B_i$ flip one uniformly selected cell of the row omitted by label $i$. These are types A and B from the score table. A report of label $j$ has the A law if $i=j$. Otherwise its law is independent of which retained row contains the flip. Indeed changing the sign of the affected column interchanges the two possibilities on the two retained rows. Any observed extra cell in the omitted row has a fresh uniform sign from that row, independently of the strip. These statements are about entire reduced states since the preparations are diagonal in the local X bases.

On the first two grids let $BA$ and $AB$ average one uniform index $i$, let $BB_{=}$ average one shared index, and let $BB_{\ne}$ average a uniformly chosen ordered pair of distinct indices. Draw underlying signs and flip locations independently given the indices. Denote the resulting mixtures by
$$
 \rho_+=\tfrac13(AA+2BB_{\ne}),\qquad
 \rho_-=\tfrac13(BB_{=}+BA+AB).
$$
For either mixture and every label, the two activity bits $00,01,10,11$ have law $(3,2,2,2)/9$. The conditional sign laws just proved imply equality of all purchased joint marginals. Append identical all-positive configurations on further grids. The score gap is
$$
 \frac{16}{135}(1-\lambda)+\frac{16}{27}\lambda
 =\frac{16(1+4\lambda)}{135}.
$$
It exceeds twice the allowed error $8\lambda/9$ exactly when $\lambda<2/7$. Together with the single common decoder this proves the sharp threshold. The equality case is attainable. The value $2/7$ refers to the stated normalization. In unnormalized coordinates, if $F=(1-\theta)L^{\otimes k}+\theta T^{\otimes k}$ with error $4\theta/9$, the same crossing is $\theta=2c/(5+2c)$ for $c=(5/9)^{k-1}$.

## 6. Reliability and exact purchase prices

For $\lambda\ge2/7$ and $1\le q\le24^k/3$ the optimum at error $4\lambda/9$ is exactly $3q$. Necessity follows by summing the $9q$ required projected rectangle hits on any grid and allowing three hits per label. Equality requires every projection to be one of the 24 strip labels. This is impossible past $24^k/3$ since the labels must be distinct.

In each grid the 24 strip labels split into eight disjoint parallel triples. For each of the $8^k$ choices of one triple per grid, the $3^k$ tuples split under adding the same offset modulo three to all indices into $3^{k-1}$ disjoint triples of joint labels. Each triple permits the common decoder. Buy any $q$ triples. Discard triples touched by erasures. Of at least $2t+1$ remaining triples at most $t$ have a replacement. Their median is within the permitted interval. This proves the claimed optimal price and the exact final demand where slope three is possible.

At the opposite endpoint, if $\lambda<1/(1+8\cdot10^{k-1})$, each tuple of full rectangles needs $q$ hits. Its Pauli witness gives half-gap $(1-\lambda)/(18\cdot10^{k-1})$ since the product of the T scores has no such coefficient. This exceeds $4\lambda/9$. Conversely $q$ hits per tuple recover $S_k$ exactly, which is an optimal estimator for $F_\lambda$. The unrestricted and Cartesian prices therefore agree with $P_k(q),D_k(q)$ of proofs.md in that weight range. An infeasible menu has infinite price.

On two grids at $q=65$ the two endpoints give the following prices.

| Weight and accuracy | Unrestricted | Cartesian |
|---|---:|---:|
| 0, exact | 603 | 792 |
| 1, error $4/9$ | 195 | 216 |

For the last column in the second row take nine and 24 labels formed from whole strip classes. Their product supplies 72 disjoint triples. For a Cartesian purchase of sizes $a,b$ the minimum number of hits for some first-grid rectangle cannot exceed $b\min(22,\lfloor a/3\rfloor,\lfloor(a+48)/9\rfloor)$. Apply the transposed inequality to the second grid. Checking all 478 choices on each axis gives $ab\ge216$. An independent implementation derives the same bound from sorted capacities of all original regions. The archive includes the four concrete purchases and checks their properties.

This proves an exact transition at the three-report threshold. It does not give every price for every intermediate weight and reliability. The original one-intervention score family fits the same risk formula by including the pulled-back observables. No unproved commutation of tensoring and arbitrary interventions is used.

## Checks, scope and credit

The one-grid sign table, static 4/9 result, classification of triples and $D+X_R$ witness are earlier NIGHTFALL work (Study 00 and Edition 20). The new argument uses the normalized family, a common strip decoder, the pair of equal-report mixtures and a simultaneous cyclic partition of strip labels. The proof uses exact input marginals with unit cost per joint report. It is silent about the resources required to perform tomography. The checks in transition.py and test_transition.py verify finite instances and the arithmetic of the threshold. They do not establish novelty or independent acceptance.
