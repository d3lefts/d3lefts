---
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
urlcolor: teal
header-includes:
  - \usepackage{amsmath,amssymb}
  - \usepackage{fancyhdr}
  - \pagestyle{fancy}
  - \fancyhf{}
  - \lhead{\small NIGHTFALL \quad / \quad Arithmetic supplement}
  - \rhead{\small Derived determination}
  - \cfoot{\thepage}
  - \setlength{\headheight}{15pt}
---

# Universal arithmetic recovery

*Standalone supplement to the December 23 unification. Based on the [December 27 working note](https://github.com/d3lefts/d3lefts/tree/d87bfbf080fce4a153a935f7f8ba603c3e87e0bc/research/nightfall/derived-determination-20261227). AI-assisted mathematical review and finite verification.*

How many evaluations determine a target when the response group is arbitrary? The obstruction is integral. For instance, knowing $2x$ determines $x$ over the rationals, yet leaves ambiguity over $\mathbb Z/2$. The minimum number of additional evaluations equals the largest of a family of finite-field minima. A single integral design achieves them simultaneously in the sense of meeting every local distance requirement at that length.

## 1. The interface and its distance

Let $L_O,L_T\leq\mathbb Z^m$ be the row groups of trusted observations and desired targets. Set $Q=\mathbb Z^m/L_O$ and $D=(L_T+L_O)/L_O$. For any abelian response group $A$, differences on a nonempty observation fiber are maps $Q\to A$. Target differences are their restrictions to $D$. A report evaluates a lifted target combination $u_i\in D$. Lifts differ by known observations. Charge one unit per indexed evaluation, allowing repetitions and unbounded coefficients. Only supplemental reports suffer up to $s$ located erasures and $t$ arbitrary changes. Put $d=s+2t+1$.

**Distance criterion.** A list works universally exactly when every deletion of at most $d-1$ entries leaves generators of $D$. Equivalently, at each prime $p$, every nonzero functional on $D/pD$ evaluates nontrivially on at least $d$ entries. The same criterion holds for an arbitrary unknown map $D\to A$.

**Proof.** Two strings at distance at most $s+2t$ can be confused by erasing up to $s$ disagreements and splitting the rest into two sets of size at most $t$. The triangle inequality gives the converse. A difference vanishing on generators vanishes on the target. If survivors span $H<D$, the nonzero finitely generated quotient $D/H$ maps onto some $\mathbb F_p$ by the structure theorem. This gives the claimed functional, and any such functional vanishing on the survivors witnesses a proper span.

For the ambient model, embed $\mathbb F_p$ additively in $\mathbb Q/\mathbb Z$. Extend the character of $D$ to $Q$ one generator $x$ at a time. If the current subgroup meets $\mathbb Z x$ in multiples governed by a least positive relation $b x$, choose the value at $x$ to solve $b y=f(bx)$ by divisibility. This respects every relation. In the absence of a relation choose zero. Finitely many generator images have a common denominator $M$, giving a witness in $\mathbb Z/M$ against the zero input on the zero fiber. $\square$

**Why enlarge the alphabet?** For $D=2\mathbb Z\subset Q=\mathbb Z$, the map $2\mapsto1$ modulo two cannot extend with that alphabet. Its embedding $2\mapsto2$ modulo four extends by $1\mapsto1$. The universal criterion does not imply surjectivity of restriction for each fixed $A$.

\newpage

# 2. Simultaneous integral attainment

Let $g_p=\dim_{\mathbb F_p}D/pD$, $G=\max_p g_p$, and let $N_p(k,d)$ be the shortest length of a linear code of dimension $k$ and distance at least $d$ over $\mathbb F_p$, with $N_p(0,d)=0$.

**Theorem.** The optimum is $\displaystyle N(D;s,t)=\max_p N_p(g_p,d)$.

**Proof.** The criterion gives the lower bound by evaluating the dual space. Write $D=\mathbb Z^r\oplus T$ with $T$ finite. Assume $D\ne0$, as the empty list handles zero. Repeating $G$ generators $d$ times bounds the maximum $n$ by $dG$. Outside torsion primes and $p\le dG$, if $r>0$, evaluation of polynomials of degree below $r$ at $r+d-1$ distinct points attains Singleton. This generic value cannot exceed the bound at a prime attaining $G$. Thus finite searches suffice.

Use $n$-row encoding matrices, padding by zero rows. At each $p\mid |T|$, choose such a matrix with $g_p$ columns. Lift the last $g_p-r$ coordinates rowwise to $T_p$, the primary summand, and prescribe the first $r$ columns modulo $p$. For $r=0$ this finishes the proof. For $d=1,2$ use $G$ invariant-factor generators, appending their sum for $d=2$. These meet Singleton. For $D=\mathbb Z$ repeat a generator $d$ times.

Otherwise $h=n-d+1\ge r+1$. Indeed a torsion prime forces this by Singleton. In the free case $r\ge2$, equality $h=r$ would give a binary systematic code with $d-1$ parity positions. Every unit message must have all parity bits set, so the sum of two has weight two, impossible for $d\ge3$.

**Tail argument.** In the space of $n\times r$ matrices let $Z$ be the union of loci where some $h$ rows have rank below $r$. Each locus has codimension $h-r+1\ge2$ over every field by the determinantal dimension formula. At a torsion prime, the prescribed free block avoids $Z$ because the full surviving matrix has independent columns. Impose those exact residues by CRT. Elsewhere the bad fraction satisfies
$$
 b_p\le {n\choose h}\left(1-\prod_{j=0}^{r-1}(1-p^{j-h})\right)
       =O(p^{-(h-r+1)}),\qquad b_p<1
$$
where strictness follows from local feasibility. In centered boxes, the density meeting all tests through $B$ beyond the torsion primes is $c\prod_{p\le B,\ p\nmid |T|}(1-b_p)$ with $c=\prod_{p\mid |T|}p^{-nr}$. The upper density lost to larger primes is bounded by the **unconditional** upper density of matrices reducing into $Z$ at some $p>B$. This tends to zero by the [Ekedahl sieve, Lemma 3.4](https://arxiv.org/pdf/2009.05862#page=14). Hence the full density is the positive limiting product. Attach the primary lifts to any good matrix. Enumeration by height with Smith tests on all surviving sets terminates. $\square$

The joint sieve adds finitely many overlapping submatrix conditions to the [rectangular unimodular density problem](https://arxiv.org/abs/1803.08785). No independence among submatrices is used.

\newpage

# 3. Design freedom and fixed catalogs

For $k>0$, $N_p(k,3)=k+m$ for the least $m\ge1$ satisfying $k+m\le(p^m-1)/(p-1)$. A parity check needs nonzero pairwise nonproportional columns. Choose distinct projective points including a basis to attain the bound by [shortening Hamming codes](https://hyperelliptic.org/tanja/teaching/CCI11/CODING.pdf#page=41).

With fixed priced indices bought at most once, each projective functional instead imposes demand $d$ on indices it detects. Test torsion primes, 2 and primes dividing any nonzero maximal free minor of size $r$ when $r>0$. Outside these primes any rationally spanning survivors retain rank. Rational deficiency already fails at 2 by projection to the free block.

Every weighted set multicover on a **nonempty** finite universe with common demand $d$ occurs for $D=\mathbb Z$. Give element $j$ a distinct prime $p_j$ and set $u_i=\prod_{j\notin S_i}p_j$, preserving costs. Prime $p_j$ detects exactly sets containing $j$. Other primes require only $d$ purchases, already forced. For an empty universe that last requirement need not hold. With $m$ singleton sets at unit cost and $d=1$, the global price is $m$ while every local price is one.

# 4. The simultaneous comparison

For cochain maps $f:A\to B$, $g:C\to D'$ of bounded finite free complexes, use $X[1]^i=X^{i+1}$ with negative differential and $\mathrm{Cone}(f)=B\oplus A[1]$ with upper-right entry $f$. Suppress tensor symbols. Take the cone of the map
$$
 \mathrm{Cone}\big(AC\xrightarrow{(f,-g)} BC\oplus AD'\big)
 \xrightarrow{(g,f,0)} BD'.
$$
This total cofiber identifies with $\mathrm{Cone}(f)\otimes\mathrm{Cone}(g)$. From the tensor to the displayed double cone, on a summand with shift flags $x,y\in\{0,1\}$ for $A,C$ and unshifted first degree $i$, multiply by $(-1)^{iy+xy}$. Indeed the tensor signs of the two internal maps are $(-1)^x,(-1)^{i-x+y}$ and those of the active $f,g$ edges are $1,(-1)^{i-x}$. Conjugation gives $(-1)^{x+y},(-1)^{x+y+i}$ and $(-1)^y,1$, respectively, as required. This construction compares the homotopy pushout to the final vertex. A cone on $f\otimes g$ is a different construction.

For a complex $E$ put $D_E=\bigoplus_j H^j(E)$. Record free ranks and dimensions of $H^j(E)[p]$ as coefficients of $z^j$ in $R_E,T_{E,p}$, and put $G_{E,p}=R_E+T_{E,p}$. At a fixed prime,
$$
 R_{E\otimes^{\mathbf L} F}=R_E R_F,\qquad
 G_{E\otimes^{\mathbf L} F,p}=G_{E,p}G_{F,p}+z^{-1}T_{E,p}T_{F,p}.
$$

\newpage

# 5. What survives cancellation

**Proof of the composition formula.** Split each cochain group onto the next boundary group, which is free. Diagonalize the inclusion of boundaries into cycles in each degree by Smith form. This decomposes the complex into free singletons and scalar pairs, allowing contractible units. Two torsion pairs with cohomology of orders $a,b$ in degrees $i,j$ tensor to the two-generator Koszul complex. A unimodular change reduces the scalars to $(\gcd(a,b),0)$. Thus cyclic groups of that gcd order occur in degrees $i+j$ and $i+j-1$. A free singleton only shifts its partner. Counting summands proves both identities without assuming a canonical splitting of the [Künneth sequence](https://stacks.math.columbia.edu/tag/0H7V). $\square$

**Pooled price.** Permit evaluations of an arbitrary homomorphism on $D_E$, including sums across degrees. For rationally acyclic $E_1,\ldots,E_L$, every $R$ vanishes. Iteration and evaluation at $z=1$ give
$$
 N(D_{\bigotimes_i^{\mathbf L}E_i};s,t)
 =\max_p N_p\left(2^{L-1}\prod_i G_{E_i,p}(1),d\right).
$$
If reports must stay within a degree, the cost is instead the sum over degrees of their individual optima. An adversary may concentrate the full budget on any one degree, and independent designs suffice.

**Scalar example.** Place $\mathbb Z\xrightarrow{p^{a_i}}\mathbb Z$ in degrees $0,1$ with $a_i\ge1$. This places the ordinary degree-zero map's cone one degree higher, using shift $[-1]$ up to sign. In the exterior model the differential wedges with the vector of scalars. Change basis to $(p^{\min a_i},0,\ldots,0)$. The remaining $L-1$ exterior generators give
$$
 H^j\cong(\mathbb Z/p^{\min a_i})^{\binom{L-1}{j-1}}\quad(1\le j\le L).
$$
For $L\ge2$ the alternating sum of lengths vanishes by $(1-1)^{L-1}$, while the error-free count is $2^{L-1}$. At $p=2$, one corruption requires $2^{L-1}+L$ reports for $L\ge3$. Indeed $m\le L-1$ supplies too few points, and $2^{L-1}+L\le2^L-1$ then holds. For $L=1,2$ the counts are $3,5$.

**Scope and attribution.** The proposed synthesis combines unrestricted integral attainment, the catalog separation and the price of graded obstructions. Coding bounds, the geometric sieve and shifted Tor are classical. Priority remains open. [The SAC comparison](https://github.com/d3lefts/d3lefts/blob/c635517bfc67cfcd038bdbf59efd17b295f10356/research/nightfall/external-methods/arithmetic-local-global-20261227/SAC_NIGHTFALL_DETERMINATION_CROSSWALK.md) motivates keeping individual degrees. Ordinary finite torsion is detected at some residue prime. This model supplies neither a test for objects invisible at every ordinary place nor a physical measurement protocol.

