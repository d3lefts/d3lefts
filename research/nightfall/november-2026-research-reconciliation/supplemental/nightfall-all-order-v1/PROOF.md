# All-order classical query simulation on binary pure-tensor character codes

NIGHTFALL — author-side proof candidate v1.0, 2026-11-25. Not independently reviewed, Lean-certified, or globally priority-cleared. No publication or repository mutation made in this session.

## 1. Statement and scope

Fix integers q >= 2, L >= 1 and T >= 1. Put V = (F_2^q)^{tensor L}, s = 2^q - 1, and R = all nonzero pure tensors whose local factors are nonzero elements of F_2^q. Write A = R union {0}, where 0 is an optional dummy query and chi_a(x) = (-1)^{x(a)} for uniform x in V*. Over F_2, nonzero pure tensors have unique local factor strings. The original oracle reveals chi_a(x) for a in R; chi_0=1 is free. Let O_x = sum_a chi_a(x) Pi_a for orthogonal projections summing to I. Allow any normalized initial state, arbitrary input-independent unitary gates, any complex workspace (finite dimensional suffices), and any effect 0 <= P <= I. Let f(x) be the T-query scalar acceptance probability.

**Theorem (author-side).** For any epsilon, delta in (0,1), there is a deterministic nonadaptive original-row classical estimator g, with values in [0,1], satisfying Pr_x(|f-g|>epsilon) <= delta, using at most

    min(q^L, N d ceil(N^2 B d 3^(d-1) K^2/(epsilon^2 delta)))

queries, where d=2T, r=d-2, h=d(d-1),

    D = sum_{j=0}^{min(r,L)} binom(L,j)(s-1)^j,
    K = 2^d (D+1)^{binom(d,2)},
    N = 2^{binom(d,2)+d},
    B = (d s^h)^d sum_{j=0}^{min(h,L)} binom(L,j).

In particular, at fixed q,T the bound is O_{q,T}((1+L)^{d(d-1)^2} /(epsilon^2 delta)), with d(d-1)^2=8T^3-8T^2+2T. This is a query bound, not a polynomial-time classical simulation. The estimate is not claimed sharp. The constants are large and the exact basis-query fallback can be better at finite L. It is not polynomial jointly in T and L. The proof also yields a bounded-degree full-cube polynomial restriction theorem (Section 7).

## 2. Source theorem and path representation

External dependency: Lovitz and Petrov, *A generalization of Kruskal's theorem on tensor decomposition*, Forum of Mathematics, Sigma 11 (2023), e27, Corollary 21 (https://doi.org/10.1017/fms.2023.20; https://arxiv.org/abs/2103.15633). For a circuit of n nonzero product tensors, at most n-2 factor positions have local span dimension >1. Over F_2 each such factor position is exactly a position where the local nonzero vectors are not all identical. Thus a minimal nonempty zero-XOR subset of distinct nonzero tensors has pairwise Hamming distances <= n-2. For slot multisets, a minimal zero-XOR subset is either one dummy zero, two equal nonzero labels, or a circuit of distinct nonzero tensors; these cases cover all possibilities. No zero tensor is supplied to the cited theorem.

Let d=2T. Introduce independent real vectors u_i in [-1,1]^A for every forward and backward query slot. Replace the oracle in slot i by O(u_i)=sum_a u_i(a)Pi_a. Its operator norm is <=1. Form the real part of the inner product of the resulting two path states with the terminal effect between them. This is a real d-linear form F, with ||F|| (supremum over independent unit cubes) <=1, since both state norms and ||P|| are <=1. It has the unique coefficient expansion

    F(u_1,...,u_d) = sum_{a in A^d} c_a product_i u_i(a_i).

On the diagonal u_i=chi(x) this is precisely f(x). Mixed initial states may be purified, with the effect tensored with identity. The proof from this point uses only multilinearity and the norm bound, not path orthogonality, ancilla dimension, effect rank, or positivity of individual coefficients.

## 3. Partition and norm-controlled contraction

For a tuple a in A^d form its slot graph G(a) on [d]: two different slots are adjacent iff their nonzero factor strings have Hamming distance <=r, or both labels are zero. There is no edge between a zero and nonzero label. Repeated nonzero labels have distance zero. By the source theorem, every minimal zero-XOR slot subset lies wholly in one graph component. Every zero-XOR subset partitions into minimal zero-XOR subsets (greedily remove one, preserving zero XOR). Consequently, any zero-XOR subset intersects each component in a zero-XOR subset.

A pattern (G,Z) consists of the exact graph and the collection Z of those connected components whose full label XOR is zero. Let H_(G,Z)(a) be the indicator of this exact pattern; these indicators partition A^d. The remaining components are called active, and their union of slots is I. Their individual XORs are nonzero. If I is nonempty, their joint XOR is nonzero: otherwise the preceding partition property applied to I forces every active component to have zero XOR. The dummy cannot occur in an active component.

For each pattern let c'_b = sum_{a:a|_I=b} c_a H_(G,Z)(a), and F_(G,Z)(v) = sum_b c'_b product_{i in I} v_i(b_i). (When I is empty, F_(G,Z) is constant.) Since the contracted labels have XOR zero, the pattern contribution on the oracle diagonal equals F_(G,Z)(chi(x)) exactly, including all signed coherent terms. Thus f is the sum of these contracted forms evaluated on the diagonal.

**Norm bound.** An elementary separable mask on A^d is a product of d functions taking values in [-1,1], one function per slot. A mask has cost C if it can be expressed as a finite signed combination/average of elementary masks with total absolute mass <=C. Costs multiply under pointwise multiplication, by taking independent choices in the representations. A coefficient mask of cost C takes a d-linear form of norm M to a d-linear form of norm <=CM, simply by multiplying its arguments coordinatewise by the slot functions and using the triangle inequality. Fixing any of its arguments to the all-ones vector preserves this bound.

To represent the near relation, identify the s possible nonzero local factors with Z/sZ, using any fixed enumeration. A near pair of nonzero labels is uniquely related by one shift vector t with at most r nonzero coordinates. There are D such shifts. Use the identity permutation on A for t=0; every other shift is a partial bijection defined on R only. For a partial bijection tau the mask 1_{b=tau(a)} (zero when undefined) equals E_xi[1_{a in dom(tau)} xi_{tau(a)} xi_b], with independent uniform signs indexed by A; define the first factor as zero off the domain. This has cost 1. Therefore the near mask has cost <=D, and its complement cost <=1+D. Enforcing all binom(d,2) pair relations gives cost <=(1+D)^{binom(d,2)}.

For a component C the zero-XOR mask is E_y product_{i in C} chi_{a_i}(y), using uniform y in V*. This has cost 1 by character orthogonality, and the nonzero-XOR mask has cost <=2. There are at most d components. Multiplying these masks gives cost <=K. No assumption about independence of label choices in actual paths is needed. Applying the mask and setting the inactive slot vectors to one proves ||F_(G,Z)||<=K. This is the step that replaces exponentially large nonprimitive multiplicities with norm-controlled coherent sums.

## 4. Polynomial nonzero-frequency fibers

Fix a pattern with k=|I|>=1 and a nonzero frequency z. Consider any active tuple b that extends to the pattern and has XOR z. In each active graph component repeatedly delete minimal nonempty zero-XOR subsets until the remaining slots are independent. The residual in each component is nonempty, since its XOR was nonzero. The union P of these residual slots is independent: any minimal zero-XOR subset of the union would lie in one component, where it is excluded. It consists of distinct nonzero labels, has size <=d, and XOR z.

Fix once and for all an independent reference set C of at most d original rows with XOR z, if such a set exists. Compare any P to C. Their symmetric difference partitions into disjoint minimal zero-XOR circuits. Each circuit intersects both C\P and P\C, because both C and P are independent. By Corollary 21, a circuit of size n varies in <=n-2 factor positions. The union J_0 of all these positions has size <=2d-2 (or zero for an empty difference), as their total size is <=2d and there is at least one circuit whenever the difference is nonempty. Every label in P agrees outside J_0 with some reference row in C: choose itself when in C, otherwise choose a C-row in its circuit.

Choose a spanning tree in each active component. Its edges join original rows differing in at most r positions. The union J_1 of their differing positions has size <=r(k-c), where c>=1 is the number of active components. Every active row agrees outside J_0 union J_1 with a reference row: follow its component tree to one of the residual rows. Since k<=d and c>=1,

    |J_0 union J_1| <= 2d-2 + (d-1)(d-2) = h.

For a fixed set J of <=h positions each active label has at most d s^h possibilities (choose a reference row, then choose local factors on J). Across k ordered slots there are at most (d s^h)^d choices. Summing over J gives B. This counts active tuples, NOT full padded paths. It holds for every z and pattern, even when c'_b has cancellations, because its nonzero support is contained in the set of extendible tuples. If no independent reference C exists, no such tuple occurs. No z=0 bound is used: nonempty active patterns cannot contribute at z=0.

## 5. Dimension-free heavy-slot truncation

For a k-linear real form G with coefficients b indexed by A^k and norm <=K, define r_i(a)=sqrt(sum_{j:j_i=a} b_j^2). We prove

    sum_a r_i(a) <= 3^((k-1)/2) K.

Choose independent uniform signs for all blocks except i. The resulting coefficient of the i-th input coordinate a is a random (k-1)-block multilinear Rademacher chaos Y_a. Orthogonality gives E Y_a^2=r_i(a)^2. Iterating the elementary fourth-moment inequality for a sum of independent signs yields E Y_a^4<=3^(k-1)r_i(a)^4: condition on the last sign block, use E(sum_j t_j xi_j)^4<=3(sum_j t_j^2)^2, expand the square, apply Cauchy-Schwarz to each pair of random coefficients, and induct on the remaining blocks. Holder interpolation gives E|Y_a| >= (E Y_a^2)^(3/2)/(E Y_a^4)^(1/2) >= 3^(-(k-1)/2)r_i(a) when r_i(a)>0 (zero case trivial). For every realization of the other blocks, optimizing the i-th sign vector yields sum_a |Y_a| <=K. Taking expectations proves the claim. This is a standard mixed Littlewood/Khintchine mechanism; see e.g. https://doi.org/10.1080/03081087.2018.1491523.

For each slot select its m largest r_i(a), or all labels if fewer than m exist. For any omitted label r_i(a)<=M/m, where M=3^((d-1)/2)K, and sum_a r_i(a)<=M. Thus the squared coefficient mass lost in that slot is <=M^2/m. Delete every term having any omitted slot label. By the union bound on squared coefficient mass, the residual has sum of squared coefficients <=d M^2/m. A retained term uses only selected original labels (dummy label, if selected, is free).

## 6. Transfer to the actual tensor-code law and simulator

For each nonempty active pattern, the residual on the oracle diagonal is a Fourier expansion with coefficients obtained by summing b_j over tuples with the same XOR z. Character orthogonality under uniform x and Cauchy-Schwarz in each fiber imply

    E_x |residual_(G,Z)(x)|^2 <= B sum_j b_j^2 <= B d 3^(d-1) K^2/m.

Keep constant patterns exactly. There are at most N=2^{binom(d,2)+d} patterns: count graphs, then choices of zero components. By Minkowski, the sum of residuals has L2 norm <=N sqrt(B d 3^(d-1)K^2/m). Choose m as in the theorem, so its squared norm is <=epsilon^2 delta. Markov's inequality gives the stated failure probability. Clamp the sum of retained terms into [0,1]; clamping cannot increase pointwise error to f in [0,1]. Query all selected nonzero labels across patterns, at most Ndm, before evaluating any retained terms. All coefficient processing and label selection depend on the known circuit and model, not the hidden secret. The q^L original pure basis rows span V, and reveal x exactly, giving the other branch of the minimum. The estimator can also be replaced by the conditional mean of f given the selected labels, which cannot increase mean squared error.

For fixed q,d, D+1=O_{q,d}((1+L)^{d-2}), B=O_{q,d}((1+L)^{d(d-1)}), and K^2 contributes degree 2(d-2)binom(d,2). The sum of exponents is d(d-1)+(d-2)d(d-1)=d(d-1)^2. Substituting d=2T gives d(d-1)^2=8T^3-8T^2+2T. No numerical crossover or optimal exponent is asserted.

## 7. General bounded low-degree polynomial corollary

The same proof applies to any real multilinear polynomial p on the original-label sign cube with degree <=d and |p|<=1 everywhere on that cube, not merely quantum acceptance. Its multiaffine extension is bounded by 1 on the whole real unit cube (independent sign averaging). Write its homogeneous decomposition p=sum_{j=0}^d p_j. For |v|_infty<=1, the coefficients of the univariate polynomial t -> p(tv) are bounded by a finite constant C_d via interpolation at d+1 fixed distinct nodes in [-1,1]. Homogenize with the dummy coordinate: P(t,v)=sum_j t^{d-j}p_j(v), so ||P||<= (d+1)C_d on the enlarged unit cube. The symmetric real d-linear polarization form F of P satisfies F(w,...,w)=P(w) and ||F||<=d^d/d! ||P||, by the standard signed polarization identity (evaluate P at sums of d unit vectors divided by d and use homogeneity). Evaluate at (1,chi_R(x)). Apply Sections 3–6 with K multiplied by this degree-dependent constant, and clamp to [-1,1] if appropriate. The same L exponent follows. This does not assume boundedness only on the code; full-cube boundedness is essential to this argument.

## 8. Significance, provenance, limitations, audit plan

For q=2 the previously certified Paper VI exact representation score obstruction is br(1+C_W)>=(4/3)^L, in the stated exact query-local representation model (repository PRs #1198, #1212). At every fixed T, the new polynomial-in-L upper bound for direct original-row scalar simulation creates an exponential separation between this representation score and sufficient query count. This is not a quantum/classical separation or a lower bound on all latent simulation methods. Internal antecedents: #1016, #1068, #1114 (two-query and cubic primitive fibers), #1228 (fixed-order primitive localization and exponential padding obstruction), #1130 (different high-dual-distance source). The present proof is an independent author-side attempt; the user's latest/other collaborator's unarchived proof was not accessible. Credit for the tensor family and one-query route remains with Claude and the existing research team.

External priority search 2026-11-25: Lovitz–Petrov (2023) supplies localization; Wang–Yuan arXiv:2610.32787 studies local exchange geometry for nonnegative tensor decompositions; Escudero Gutiérrez–Saucedo–Palazuelos arXiv:2609.05201 gives completely bounded root-influence and nonadaptive simulation on independent/full-cube blocks; Girish–Mittal–Nehoran–Raz arXiv:2609.35327 studies biased product and slice distributions; Turturean arXiv:2611.09773 reports full-cube AA proof. Standard mixed Littlewood inequality is prior art. No identical uniform binary pure-tensor-code original-query all-fixed-order theorem located in targeted searches. Not an exhaustive worldwide priority clearance. Novelty candidate is the exact graph-pattern mask contraction + active-fiber transfer, not the individual ingredients. See also #1123 for the earlier same-model audit and stronger basis fallback.

Non-author audit targets (no review claimed): (i) verify LP over F_2 and duplicate/dummy exceptions; (ii) confirm graph mask factorization even with far pairs between active and contracted slots; (iii) attack the assertion that zero XOR cannot span active components; (iv) verify the symmetric-difference anchor and spanning-tree support budget; (v) replay the mixed norm and clipping/error inequalities, including degenerate sectors and T=1. The accompanying finite checker is a separate exact test of graph partition, contraction identity, masks and padding, not certification of the infinite theorem. Lean terminal and independent review remain open. Stop rule: complete proof and finite checks, preserve this checkpoint; do not publish or change public repository without owner direction.
