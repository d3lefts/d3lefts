# NIGHTFALL Research · Synthesis 21
## Protected answers, invisible phases and the cost of a Cartesian purchase

Technical notes for pages 11–18, 27 December 2026. These proofs and checks are proposed extensions of the earlier work by Devin J. Wright. This AI-assisted draft awaits outside review. It makes no priority claim.

### 1. From a task to a filtration

Let $V$ be a finite-dimensional vector space over a field and let $A$ consist of $m$ indexed subspaces $L_i\le V^*$. One report gives all coordinates of the evaluation on a basis of $L_i$. Separate labels are charged separately. A block can be lost or replaced as a whole. Write
$$
w_A(x)=|\{i:L_i(x)\ne0\}|,\quad E_j(A)=\operatorname{span}\{x:w_A(x)\le j\},\qquad W_q(A)=E_{q-1}(A)^\perp.
$$
Here $L_i(x)\ne0$ means some functional of $L_i$ is nonzero on $x$. Set $E_{-1}=0$. The set of inputs is the whole space. For $s$ erasures and $t$ arbitrary replacements let $q=1+s+2t$.

For a linear scalar task $f$, a decoder exists exactly when $f\in W_q$. A difference of weight at most $s+2t$ yields a common received word. Erase up to $s$ differing labels and split the remaining disagreements between two possible error patterns of size at most $t$. Conversely, a common received word implies weight at most $s+2t$ for the difference of the underlying inputs. All compatible inputs thus have the same answer if $f$ annihilates $E_{q-1}$. The same reasoning applies coordinate by coordinate to a linear map. It follows that
$$
W_q(A)=\bigcap_{D\subseteq[m],\ |D|<q}\sum_{i\notin D}L_i .
$$
For each $D$ the annihilator on the right consists of the directions supported in $D$. Taking their span proves the identity. All $W_q$ beyond $m$ are zero.

Define an ideal in the formal symmetric algebra of the dual by
$$
I_q(A)=\sum_{S\subseteq[m],\ |S|=q}\prod_{i\in S}(L_i).
$$
For a subspace, parentheses denote its generated ideal. We have
$$
(W_q)^q\subseteq I_q,\qquad W_q=\{f\in V^*: f^q\in I_q\}=\sqrt{I_q}\cap V^*.
$$
To see the inclusion, take a product of $q$ potentially different elements of $W_q$. Expand the next one into a sum of forms from indices not yet used along the corresponding expansion branch. This is possible since fewer than $q$ indices have been used. Each term has its $q$ factors drawn from distinct blocks. Conversely every such product vanishes on each input of weight less than $q$. If any positive power of $f$ belongs to the ideal, $f$ must vanish on those inputs. This argument works over finite fields as well. We use formal polynomials, with no quotient by equations of all functions on a finite field.

The December 23 note proves a point threshold using the classical product-of-linear-forms criterion. The point here is to resolve all linear tasks after that threshold. No assertion follows about saturation of a general positive-dimensional edit locus, multiplicities or equality of its ideals.

### 2. Tensor product of reports

The observation $A\boxtimes B$ on $V\otimes U$ has all $mn$ blocks $L_i\otimes M_j$, where $M_j$ are the blocks of $B$. Then
$$
 W_q(A\boxtimes B)
 =\sum_{\substack{1\le i\le m,\ 1\le j\le n\\ij\ge q}} W_i(A)\otimes W_j(B).
$$

For a simple tensor of tasks $f\otimes g$ on the right with a nonzero evaluation on $z$, $f$ detects the contraction $(1\otimes g)z$. There are at least $i$ active row blocks on this contraction. Pick an element $\ell$ of each such block with nonzero evaluation. Then $g$ detects $(\ell\otimes1)z$, giving at least $j$ active columns in that row. Thus $w(z)\ge ij$. A nonzero linear combination that detects $z$ has a term that detects it.

For the reverse inclusion take a basis extending along $E_{-1}\subseteq E_0\subseteq\cdots\subseteq E_m$. At step $i$ extend with actual vectors of weight $i$, which exist in sufficient number by definition of the span. A dual vector for a positive-level basis vector lies in $W_i$. Use the corresponding basis for $B$. Each product of two primal basis vectors has weight the product of the levels, including zero. A form in $W_q$ therefore has zero coefficients in its dual basis at all pairs of levels with $ij<q$. The remaining coefficients lie on the right. This proof works for arbitrary input tensors and mixed linear tasks.

In particular if $a_i=\dim E_i-\dim E_{i-1}$ and $b_j$ denotes the corresponding increments for $B$, then
$$
 \dim W_q(A\boxtimes B)=\sum_{ij\ge q}a_i b_j .
$$
The low-weight **span** here generally differs from a generalized Hamming weight, which fixes a dimension and minimizes a support union. For quantum marginals use real spaces of Hermitian operators, including trace in each block. At $q$ no larger than the number of reports every direction of lower weight is traceless, so a sufficiently small multiple can be added to and subtracted from the maximally mixed state. Thus the linear test is exact also on the full density-matrix set in that range. Constants stay known when all information is lost.

### 3. The phase interpretation

Let $C$ be a binary linear code, viewed as an input space with one report for each bit. For $f\in C^*$ define
$$
 |\psi_f\rangle=|C|^{-1/2}\sum_{x\in C}(-1)^{f(x)}|x\rangle .
$$
By the character criterion in part B of the December 23 note, $f$ and $g$ yield identical marginals on every set of size at most $k$ exactly when $f-g$ vanishes on the span of codewords of weight at most $k$. One direction follows by tracing out matrix entries whose indices differ off the retained sites. For the other direction the Pauli flip on the support of a short codeword $v$ has expectation $(-1)^{f(v)}$. Hence the differences of indistinguishable characters are exactly $W_{k+1}$. Each class has $2^{\dim W_{k+1}}$ orthogonal states, since summing a nontrivial character over the code gives zero.

Consequently the invisible phase bits for $C\otimes D$ are $\sum_{ij>k}a_ib_j$. The binary span of 100 and 011 has levels 1 and 2. The levels of its tensor square are 1, 2, 2 and 4. This character calculation makes no completeness assertion for arbitrary code phases or mixed states.

### 4. Exact multiple covering under equal partitions

Suppose each useful unit-cost label covers a nonempty subset of $N$ demands. Assume the labels split into $B\ge1$ disjoint classes such that within class $i$ the covered subsets partition all demands into $c_i$ equal pieces. Sort $c_1\le\cdots\le c_B$. The single-copy price to hit each demand $r$ times is $p(r)=\sum_{i=1}^r c_i$.

With $k$ copies use all demand tuples and report tuples. Each report covers the Cartesian product of the component sets. Labels may be bought at most once. Define $C(\alpha)=\prod_{j=1}^k c_{\alpha_j}$ for $\alpha\in[B]^k$ and let $C_{(\ell)}$ list these numbers in increasing order with repetitions. For $1\le q\le B^k$ the unrestricted and Cartesian prices are
$$
 P_k(q)=\sum_{\ell=1}^q C_{(\ell)},\qquad
 D_k(q)=\min_{\substack{r_j\in[B]\\\prod_j r_j\ge q}}\prod_j p(r_j).
$$
Larger demands are impossible. Each tuple of classes gives a disjoint bundle of $C(\alpha)$ labels covering every demand exactly once. Each of those labels covers $N^k/C(\alpha)$ demands. Buying the $q$ cheapest whole bundles attains the first bound. Sorting individual labels by descending total hits lists exactly those bundles, up to ties. One fewer label cannot reach $qN^k$ total hits. This proves optimality, including the case $k=1$. For a Cartesian purchase, actual minimum hits multiply because demands attaining the individual minima can be paired. Costs multiply as well, giving the second formula. Both models buy joint reports. Neither supposes that the unknown input is a product state.

### 5. Worst-demand rate

Let $M_k=\max_q D_k(q)/P_k(q)$ over feasible positive integer demands. Let $F$ be the lower convex boundary of the points $(\log r,\log p(r))$. Since $p(r)/r$ is nondecreasing, all slopes are at least one. For each edge of slope $1+a$ with $a>0$, put
$$
 H_a=\min_{1\le r\le B}\frac{p(r)}{r^{1+a}},\qquad
 Z_a=\sum_{\ell=1}^B c_\ell^{-1/a},\qquad
 R=\max\big(\{1\}\cup\{H_a Z_a^a\}_a\big).
$$
Then $\lim M_k^{1/k}=R$, and $R>1$ precisely when the class sizes are not all equal.

If $B=1$, the single demand level gives equality of the prices. Otherwise for $x=(\log q)/k$, monotonicity of $F$ and Jensen's inequality give $D_k(q)\ge\exp(kF(x))$. To round the convex bound, take the two endpoints of an edge containing $x$, interpolate, and round the number of larger endpoints up. The capacity is still at least $q$, and the extra cost factor is at most $p(B)/p(1)$. At a positive excess slope the convex bound is $H_a^k q^{1+a}$. At slope one it is $p(1)^k q$, bounded by $P_k(q)$.

For the cheapest $q$ costs, Hölder on $1=C^{1/(1+a)}C^{-1/(1+a)}$ gives
$$
 q^{1+a}\le P_k(q)\left(\sum_{\ell=1}^q C_{(\ell)}^{-1/a}\right)^a\le P_k(q)Z_a^{ak}.
$$
Thus $M_k\le(p(B)/p(1))R^k$. For the reverse estimate group all tuples by the multiplicities of their class indices. At most $(k+1)^B$ groups occur. For each positive excess a group with $b$ tuples of common cost $C$ satisfies $bC^{-1/a}\ge Z_a^k/(k+1)^B$. At demand $b$, $P_k(b)\le bC$ and $D_k(b)\ge H_a^k b^{1+a}$, so
$$
 M_k\ge (H_a Z_a^a)^k/(k+1)^{Ba}.
$$
Taking roots proves the limit. If precisely $m<B$ classes have minimum size $c$, take the first positive excess edge from $r=m$. Its intercept has $H_a=c/m^a$ and $Z_a>mc^{-1/a}$. This gives $R>1$. If all sizes coincide, all $p(r)=rc$ and the rounding factor is bounded by $B$.

### 6. The 9k-qubit application and the scope of the claim

In a $3\times3$ grid, each eligible region omits two cells aligned in a row or column, possibly along with others. It therefore avoids all complements of permutation matrices. A label for $k$ grids supplies one full joint marginal on the union of its component regions. Set $L=(I+\sum_R X_R)/18$ with $R$ running over all nine $2\times2$ rectangles. The target is $\operatorname{tr}(\rho L^{\otimes k})$ for an arbitrary state on $9k$ qubits.

For each tuple of full rectangles let $P$ be its Pauli product. States $(I\pm P)/2^{9k}$ agree on every label missing even one site of its support, and differ in score by $2\cdot18^{-k}$. Thus every such tuple needs $q=1+s+2t$ hits even for error strictly below $18^{-k}$. With that many hits, each Pauli expectation has a strict majority of correct copies despite erasures and replacements. Identity slots can be extended to arbitrary full rectangles. This suffices for the exact task. Inputs and the damage may both be correlated.

A strip of two rows or columns, bare or with one extra cell of the third line, covers three rectangles. Two rectangles in an eligible region must have a row pair or a column pair in common since otherwise their symmetric difference is forbidden. Their union then includes the third rectangle of the strip. Hence there are 24 labels covering three. Every fixed rectangle has 22 eligible supersets. Among 32 choices of omitted cells in its complementary cross, exactly 1 empty, 5 singletons and 4 nonattacking pairs fail eligibility. The eight strip classes partition the rectangles, leaving 14 single-hit labels per rectangle. Group these into 14 additional classes of size nine. Among the 478 legal labels, 328 have no full hits.

There are $\binom{k}{j}8^{k-j}14^j$ bundles of cost $3^{k+j}$. The upper feasible demand is $22^k$. At two grids and $q=65$, buy the 64 bundles of cost nine and one bundle of cost 27. A Cartesian purchase requires at least 792 labels. The exact menus and a separate direct verifier are included. The earlier intervention problem asks about a different observable $T$ at error $4/9$. The companion threshold.md derives both targets and their prices from one risk relation, with an exact threshold for when three reports suffice.

The boundary in section 5 passes through $r=1,8,22$. Indeed, $\log(9\exp(x)-48)$ is concave on the second interval and the first segment has unit slope. The excess is $a=\log(150/24)/\log(22/8)-1$ and
$$
 R=(1+(14/8)\,3^{-1/a})^a,\qquad R^k/(k+1)^a\le M_k\le8R^k.
$$
Only $k+1$ cost classes enter the lower bound, and the two upper rounding factors are 8 and 150/24. The included rational interval check gives $1.3534614229<R<1.3534614230$.

### 7. Why approximation needs a different test

When report $i$ omits bit $i$ of $n$ signs, with any one report surviving, their arithmetic mean is estimated to exact minimax error $1/n$. For the upper bound set the missing sign to zero. The opposite fillings give the lower bound. Any single function that each survivor could compute exactly would be invariant under every bit flip. It is constant and its best error for the mean is 1. Thus exact recovery of a fixed approximate representative does not price all approximate procedures.

For source comparisons and technical context see pages 19–21 of the synthesis. All computational checks in the package concern finite instances or explicit numerical enclosures.
