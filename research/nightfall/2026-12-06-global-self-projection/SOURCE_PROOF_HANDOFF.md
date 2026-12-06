# Frozen manuscript proof-equivalence handoff

Source: 9f74be69fb91fbde4296d3d92d89c348c8abd874 / research/nightfall/2026-12-06-global-self-projection/Global_Self_Projection.tex. Source blob 42dcaeed22286b3172f119664a094fd33ee09da4.
Each numbered statement and its proof are extracted verbatim from the frozen source (not independently certified). Implementation routes are author-side proposed proof obligations. No completion status is inferred from this index. Exact statement audit, Lean elaboration, kernel checks and non-numbered coverage remain required.

## 3.1 — Minimum exact local representation
Source lines 102–113.
Implementation route: Represent each local state as a finite-dimensional Fq-module; the fiberDual submodule is concrete. Define least closure by infimum over feasible tuples or span of paths. Prove containment in fiberDual using pullback_fiber and record_row_fiber; choose basis and surjective coordinate map; count range via finite vector-space cardinality. Construct local decoder and strong update using factor_right_inverse; prove all cardinal and bit-width claims.

```latex
\begin{theorem}[Minimum exact local representation]\label{thm:local}
Over $\mathbb F_q$, the simultaneous minimum local alphabet sizes are $q^{v_i}$, even for nonlinear encoders and updates. Consequently the minimum fixed-width state memory is $\sum_i v_i$ field symbols. A linear construction attains the bound simultaneously at every node. A proper projection exists exactly when $\sum_i v_i<\sum_i n_i$.
\end{theorem}
\begin{proof}
For any feasible encoders, define $U_i$ as the space of linear functionals constant on each fiber of $e_i$. Record preservation gives $\operatorname{row}(C_i)\subseteq U_i$. If $u\in U_i$ and $e_j(x_j)=e_j(\tilde x_j)$, compare two complete initial states differing only in component $j$. Their encoded inputs agree, hence their next encoded states at $i$ agree. Since $u$ is constant on fibers, $uA_{ij}(x_j-\tilde x_j)=0$. Thus $uA_{ij}\in U_j$. By leastness, $V_i\subseteq U_i$ for each $i$. If $B_i$ has basis rows of $V_i$, each fiber of $e_i$ is contained in a fiber of $B_i$. The full local state space realizes every one of the $q^{v_i}$ values of $B_i x_i$; hence the claimed cardinality lower bound.

For achievability take $z_i=B_i x_i$. Closure gives matrices $D_{ij}$ with $B_iA_{ij}=D_{ij}B_j$, and $C_i=E_iB_i$. Hence
\[
 z'_i=\sum_jD_{ij}z_j,\qquad o_i=E_i z_i.
\]
This realization uses only the prescribed local inputs and does not query discarded state. It achieves the lower bound and preserves every record history by induction. Local fixed-width encoders need $v_i$ field symbols each. The criterion for strict saving follows.
\end{proof}
```

## 3.2 — Exact edge capacities
Source lines 116–125.
Implementation route: Use range_card_le with sender message as e and B_i A_ij as B. Need receiver same-message lemma under no relay and fixed other components; attain basis of image at all edges simultaneously.

```latex
\begin{corollary}[Exact edge capacities]\label{cor:comm}
Assume each tick consists of one simultaneous round of deterministic, fixed-width point-to-point messages in field symbols, with each outgoing message depending only on the sender's current encoded state and no relay within a tick. For $j\ne i$, the minimum width in field symbols on edge $j\to i$, simultaneously attainable with the minimum state memory, is
\[
 b_{ij}=\rk(B_iA_{ij}).
\]
No message is needed if this rank is zero.
\end{corollary}
\begin{proof}
The sender can encode the linear image $D_{ij}z_j$ in $b_{ij}$ field symbols using a basis of its image, and the receiver can sum the contributions. For necessity, hold every other local initial state fixed and vary $x_j$. If two choices send the same message on $j\to i$, the receiver sees the same own state and the same incoming messages from other nodes. Its next encoded state agrees. By Theorem~\ref{thm:local}'s fiber argument, its next $B_i x'_i$ agrees, so the two choices have the same $B_iA_{ij}x_j$. This map has $q^{b_{ij}}$ possible values, which must be distinguished. The necessity argument uses tick zero alone, under the full-product initial-state assumption and the simultaneous no-relay condition. It therefore applies at every restart from such a domain.
\end{proof}
```

## 3.4 — Exact local record realization
Source lines 147–156.
Implementation route: Use card_context_le and contextual_word_law. Complete finite normalized kernel pushforward, factorization into local kernels, deterministic local decoder from tick zero, finite quotient instances; prove independent local next-state sampling and locality.

```latex
\begin{theorem}[Exact local record realization]\label{thm:record}
On the full product domain, $\mu_i$ is the simultaneous minimum local alphabet size for all exact record-only replacement networks on the original graph, with deterministic local initialization, arbitrary local updates and deterministic local record decoding. The stochastic case permits independent local randomness at each tick. No communication cap other than the graph and one simultaneous round of full labels is assumed. In particular, the minimum equals the minimum for local initial encoders followed by arbitrary centralized record generation.
\end{theorem}
\begin{proof}
If two initial values of block $i$ have the same encoded label, fixing all other blocks gives the same complete replacement initial state. Its record law is then identical for the two inputs, so every feasible encoder refines $\equiv_i$. This proves the lower bound even with centralized continuation.

For achievability let $e_i$ be the class map and choose a representative $r_i(z_i)$ of each class. Put $e(s)=(e_i(s_i))_i$ and $r(z)=(r_i(z_i))_i$. Changing one coordinate at a time shows $\mathcal L(s)=\mathcal L(r(e(s)))$. In particular the local record is constant on its class. Initialize by $z=e(s)$. At each tick, node $i$ samples a temporary value $s'_i$ from $K_i(\cdot\mid (r_j(z_j))_{j\in N(i)})$ and stores $e_i(s'_i)$. All temporary values and representatives may be discarded before the next tick; they are not persistent memory. Equivalently the local transition is a precomputed kernel on the incoming class labels, obtained by summing $K_i$ over each output class. It can therefore be specified without reconstructing a microscopic state at runtime. This does not bound the cost of constructing, storing, or sampling that kernel: explicit tables may be exponentially large in the number of incoming label bits, and a direct evaluation can require microscopic working space. The updates are independent given the current labels, and use only original incoming edges.

To prove preservation, induct on the number of recorded ticks. At zero the record agrees. For a longer word from $s$, the original law equals that from $r(e(s))$. Its first transition is exactly the product law sampled by the replacement before re-encoding. Conditional on the sampled $s'$, the induction hypothesis identifies the remaining record law of the replacement initialized by $e(s')$ with that of the original from $s'$. Summing over $s'$ establishes equality for the whole word. Thus the class alphabets attain the lower bound. The proof requires neither equality of the distribution of future encoded microscopic states nor a Markov quotient of trace classes.
\end{proof}
```

## 3.5 — Randomized initialization can reduce memory
Source lines 159–164.
Implementation route: Explicit state type Sum P Unit, three-state reduced model. Define p in [0,1], compute all word laws, distinct p via two records, randomized initialization mixture; prove necessity three states via deterministic output classes.

```latex
\begin{proposition}[Randomized initialization can reduce memory]\label{prop:randominit}
For finite stochastic networks, the deterministic-initialization hypothesis of Theorem~\ref{thm:record} is essential. Even one component can have arbitrarily many distinct predictive laws while an exact replacement with randomized initialization requires only three states.
\end{proposition}
\begin{proof}
Choose a finite set $P\subseteq[0,1]$ containing $0,1$ and at least one interior point. The original states are $s_p$ for $p\in P$, all with record zero, and an absorbing state $b$ with record one. Set $s_p\to b$ with probability $p$ and $s_p\to s_0$ with probability $1-p$; hence $s_0$ is absorbing. The initial state $s_p$ generates the record word $0,1,1,\ldots$ with probability $p$ and $0,0,0,\ldots$ otherwise. All $|P|+1$ states have distinct predictive laws. The replacement has states $z_0,z_1,z_b$ with records $0,0,1$, respectively, and deterministic transitions $z_0\to z_0$, $z_1\to z_b$, $z_b\to z_b$. Initialize $s_p$ to $z_1$ with probability $p$ and to $z_0$ otherwise; initialize $b$ to $z_b$. This exactly reproduces every record law. Two zero-record states are necessary to produce different conditional future laws, and a one-record state is necessary for $b$, so three states are minimal with deterministic record decoding.
\end{proof}
```

## 3.6 — Linear three-tier minimum
Source lines 167–176.
Implementation route: Central space = span of all pulled-back record rows; equality of all records iff annihilator. Show local contextual classes are cosets of annihilator of restricted space. Linear right inverses give weak update, retain graph; use 3.1 and image cardinality.

```latex
\begin{corollary}[Linear three-tier minimum]\label{cor:recordlinear}
For the finite-field linear model, the centralized, arbitrary local record, and homomorphic local minima in field-symbol units are respectively
\[
 \dim \mathcal W,\qquad \sum_i p_i,\qquad \sum_i v_i,
\]
where $P_i=\mathcal W|_{S_i}$ and $p_i=\dim P_i$. The arbitrary local record minimum is attained on the original graph without an extra tick. The construction gives a simultaneous edge-width upper bound of $\rk(Q_iA_{ij}R_j)$ field symbols for $j\ne i$, with $Q_i,R_j$ defined in the proof. Optimizing these widths over arbitrary record-only realizations is a separate problem. The strong-tier edge lower bound does not transfer: the weak update need not produce the original encoded next state, and its right inverses may be chosen differently.
\end{corollary}
\begin{proof}
Two values of block $i$ are contextually equivalent exactly when their difference is annihilated by $P_i$, since full record histories are the linear evaluations in $\mathcal W$. Hence $\mu_i=q^{p_i}$. More explicitly, choose $Q_i$ with basis rows of $P_i$ and a linear right inverse $R_i$. The local replacement stores $z_i=Q_i x_i$ initially and updates $z_i'=\sum_j Q_iA_{ij}R_jz_j$. The product representative differs from the original by an element of $\mathcal W^\perp$; the latter is $A$-invariant. Repeating the replacement therefore preserves all records. The other minima were established above. The construction needs only original incoming labels. The matrices $Q_iA_{ij}R_j$ may be computed offline; online evaluation can accumulate the $p_i$-symbol output directly, without constructing the microscopic representatives. This is a particular linear implementation, not an optimal total-space or runtime result. On edge $j\to i$, send the contribution $Q_iA_{ij}R_jz_j$ using coordinates in a basis of its image; this attains the stated upper bound.
\end{proof}
```

## 3.7 — Hidden dependence and dynamical closure
Source lines 181–190.
Implementation route: Use actual conditional uniform fiber law, private subspace sum; product rectangles in a fiber have single private-coset label. Data processing lower bound and exact product mixture upper; rank-nullity. Do not replace Wyner minimization by rank definition. Recover GEBlockProductSupport/GEFixedPartitionOptimum/GECommonSubcodeEntropy after statement equivalence.

```latex
\begin{theorem}[Hidden dependence and dynamical closure]\label{thm:decomp}
With the three memory minima of Corollary~\ref{cor:recordlinear} and the uniform initial law,
\begin{equation}\label{eq:decomp}
 \boxed{\Delta=C_W(X\mid Y)+\sum_i(v_i-p_i),\qquad C_W(X\mid Y)=\sum_i p_i-\dim \mathcal W.}
\end{equation}
The information identity assumes the full uniform initial law; the worst-case memory statements do not. The first term is residual distributed dependence under a centralized operational description. The second is the additional memory required by the stronger local dynamical closure condition. Corollary~\ref{cor:recordlinear} gives a decentralized record realization at that cost; the additional term is specific to homomorphic closure.
\end{theorem}
\begin{proof}
The memory minima are given by Corollary~\ref{cor:recordlinear}. Put $K=\ker B$, $K_i=K\cap S_i$ (using the natural block embedding), and $K_{\rm priv}=\bigoplus_i K_i$. Each conditional law is uniform on an affine translate of $K$. For any product mixture realizing that law, every positive-weight product support is contained in the affine fiber. Varying a single coordinate block inside such a rectangle (a Cartesian product of local supports) gives differences in $K_i$. Therefore the coset label modulo $K_{\rm priv}$ is constant on every conditional product component. Its entropy is $\dim K-\dim K_{\rm priv}$, so it lower bounds the Wyner objective by data processing. Conversely, conditioning on that coset label yields the uniform product law on a translate of $K_{\rm priv}$, and attains the bound. Since $K_i=P_i^\perp$, rank-nullity gives $\dim K-\dim K_{\rm priv}=\sum_i p_i-\dim \mathcal W$. Subtracting and adding $\sum_i p_i$ in the definition of $\Delta$ proves the decomposition.
\end{proof}
```

## 3.8 — Controlled contextual realization
Source lines 198–203.
Implementation route: Use contextual_word_law for every open-loop word. Product action locality and normalized local kernel factorization. Prove feedback transcript probability product over causal choices, seed conditioning; do not conflate with policy-specific minima.

```latex
\begin{theorem}[Controlled contextual realization]\label{thm:controlled}
Define the contextual relation as in Theorem~\ref{thm:record}, but with equality of record laws required for every finite open-loop action word. The corresponding local class counts are the simultaneous minimum local alphabets for exact controlled record-only reproduction. They are attained on the original graph, with access only to the corresponding local action. The resulting replacement also preserves the joint record and action laws under any common record-driven causal policy, including distributed feedback policies.
\end{theorem}
\begin{proof}
The lower bound follows by fixing the other initial states and an action word witnessing distinct laws. For the upper bound choose a representative of each contextual class. For any fixed action word, replacing initial components one at a time preserves its record law. Use the representative-based local kernel of Theorem~\ref{thm:record} with $K_{i,a_i}$ in place of $K_i$. Induct on word length, first applying the initial action to the representatives and then applying the induction hypothesis to the remaining word from each sampled next state. This proves equality for every fixed word. For a deterministic feedback policy, a given joint record history determines its action word; the probability of that history under the policy equals its probability under that fixed word, by the causal factorization. Integrating over common policy seeds proves the randomized case. Internal controller state may be retained explicitly; if it is separately minimized, it is a different problem.
\end{proof}
```

## 3.9 — Controlled linear three-tier minimum
Source lines 205–214.
Implementation route: Use action-word linear difference propagation (offset cancellation), span closure under every mode, then 3.1,3.6,3.7,3.8. Local action a_i hypothesis explicit.

```latex
\begin{corollary}[Controlled linear three-tier minimum]\label{cor:controlledlinear}
Suppose $x'_i=\sum_j A_{ij}^{a_i}x_j+b_i^{a_i}$ over $\mathbb F_q$, with the actions and offsets known at the corresponding receiving node. Write $A^a$ for the stacked matrix. Define $\mathcal W_*$ as the least full row space containing $\operatorname{row}(C)$ and closed under right multiplication by every $A^a$. Define $V_{*,j}$ by closing the local record rows under every individual pullback $V_{*,i}A_{ij}^{a_i}$, and put $P_{*,i}=\mathcal W_*|_{S_i}$. Then the three minima for universal controlled realization, in field-symbol units, are
\[
 \dim \mathcal W_*,\qquad \sum_i\dim P_{*,i},\qquad \sum_i\dim V_{*,i}.
\]
They hold against nonlinear encoders. The conditional Wyner and closure decomposition of Theorem~\ref{thm:decomp} holds with these spaces under uniform initial states, and the weak and strong realizations preserve record-driven feedback.
\end{corollary}
\begin{proof}
Under a fixed action word, differences of initial states propagate by products of the matrices $A^a$; offsets cancel. Consequently equality of all controlled record histories is exactly annihilation by $\mathcal W_*$. Its basis gives a closed centralized affine realization. Theorem~\ref{thm:controlled} gives the local record minima; choosing right inverses of the local predictive bases yields the same explicit affine update as in Corollary~\ref{cor:recordlinear}, with the offset projected onto the receiving basis. For strong quotients apply the fiber argument of Theorem~\ref{thm:local} separately for every allowed local action; closure under all pullbacks is necessary and sufficient. The spaces contain their respective record rows and $\mathcal W_*\subseteq\bigoplus_i V_{*,i}$ by invariance under all modes. The affine-fiber proof of Theorem~\ref{thm:decomp} depends only on these spaces and the uniform input, so it applies unchanged. Feedback preservation follows from Theorem~\ref{thm:controlled}, or directly by the strong commutation identities.
\end{proof}
```

## 4.1 — Interventional completeness for finite deterministic networks
Source lines 225–232.
Implementation route: Existing receipt covers activation_relation and context_product. Complete quotient cardinalities and actual centralized/local lower+upper realization on augmented alphabet using classMap_eq, card_context_le, strong quotient attainment.

```latex
\begin{theorem}[Interventional completeness for finite deterministic networks]\label{thm:activegeneral}
Assume that for each node every context reset holding that node and setting all other nodes to arbitrary prescribed constants is available. The equality relation on full record histories for all words of the enlarged mode alphabet is exactly equality of $T$. Consequently the minimum centralized predictive alphabet is $\prod_i |T_i|$, and the minimum local record-only alphabets are $|T_i|$. These are the original strong local alphabets, with no assumption of linearity. In log-cardinality units the centralized active minimum equals the original strong local memory. If binary registers are rounded separately, the equality concerns unrounded log-cardinalities rather than the rounded sum.
\end{theorem}
\begin{proof}
Write $s\sim^+t$ if their records agree under all enlarged mode words. This equivalence respects each original transition and each context operation, since any such operation may be prepended to a continuation word. Define a local relation $u\approx_i v$ by $(u,b_{-i})\sim^+(v,b_{-i})$ for every context. Records agree on these classes. If $s\sim^+t$, applying the context operation holding $i$ gives $s_i\approx_i t_i$. Conversely, if all coordinates are locally equivalent, replacing one coordinate at a time gives $s\sim^+t$. Thus $\sim^+$ is a product relation.

If two input tuples agree in every $\approx_i$ class, the corresponding global states are $\sim^+$-equivalent. After any original mode their global next states remain equivalent, hence every next coordinate agrees in its $\approx_i$ class. The tuple of local relations is therefore a feasible strong quotient of the original network. By coarsestness, $\approx_i$ refines $E_i^*$. In the opposite direction the original strong quotient respects every context operation: a held class stays fixed and a reset class is known from its constant. Hence it reproduces all enlarged histories and equality of $T$ implies $\sim^+$. The relations coincide. The alphabet bounds follow from distinct deterministic histories and the contextual characterization of Theorem~\ref{thm:controlled}; the original strong quotient with reset labels attains both bounds.
\end{proof}
```

## 4.2 — Exact intervention--architecture duality
Source lines 244–258.
Implementation route: Use polynomials in commuting diagonal scalar modes; isolate signature class via product of Lagrange factors, prove projectors act on each block. Show word-row span closed under these projections and original block pullbacks; converse invariant direct sum. Count signatures via finite function cardinality.

```latex
\begin{theorem}[Exact intervention--architecture duality]\label{thm:actlinear}
Let $\mathcal W_D$ be the centralized predictive row space for words in the original linear modes and the scalar modes. Then
\[
 \mathcal W_D=\bigoplus_{g\in\mathcal G_D} V_g^{\mathcal G_D},\qquad
 M_{\rm central}^{D}=M_{\rm hom}(\mathcal G_D).
\]
In particular, pairwise distinct node signatures activate the entire original singleton strong closure $\bigoplus_i V_i$. If every original mode is invertible and $q>2$, one can choose all scalar modes invertible: $b=\lceil\log_{q-1}r\rceil$ scalar modes suffice for $r$ nodes. Over any finite field $b=\lceil\log_q r\rceil$ modes suffice if zero scalars are permitted. These are sufficient alphabet sizes for a pair-separating signature; Corollary~\ref{cor:scalarcount} gives their universal optimality. They are not lower bounds on the number of experiments for a particular network.
\end{theorem}
\begin{proof}
The usual predictive word space is the least full row space containing the output rows and invariant under right multiplication by all original and scalar modes. For each signature group $g$ and every other group $h$, choose a mode $b(h)$ on which the signatures differ. The polynomial in commuting scalar matrices
\[
 \prod_{h\ne g}\frac{D^{b(h)}-\lambda_h^{b(h)}I}{\lambda_g^{b(h)}-\lambda_h^{b(h)}}
\]
is precisely the projector onto $S_g$: it is one on $g$, zero on every other group. The empty product is the identity. Invariance under each scalar matrix implies invariance under their linear combinations and products, so $\mathcal W_D$ contains its separate group projections. Its group row spaces contain the local records and are closed under every individual grouped coupling pullback, by first multiplying by an original mode and then projecting onto the desired source group. Thus they contain $V_g^{\mathcal G_D}$. Conversely the direct sum of these minimal spaces contains the record rows and is invariant under each original mode by closure, and under each scalar mode because that mode is scalar on each group. Minimality gives equality. The rank formula follows from controlled linear observability. Assign distinct words of length $b$ over $\mathbb F_q$ (or $\mathbb F_q^\times$) to the $r$ nodes to obtain the stated constructions. If all modes are invertible, every finite word is a permutation of the full finite state space.
\end{proof}
```

## 4.3 — Sharp universal scalar-mode count
Source lines 262–267.
Implementation route: For colliding signatures use two-register reversible construction in source proof; all scalar modes act identically on pair, so canceled branch stays invisible. Explicit q-ary/q−1-ary injection and pigeonhole; q=2 nonzero alphabet singleton.

```latex
\begin{corollary}[Sharp universal scalar-mode count]\label{cor:scalarcount}
Among scalar-mode families chosen for $r\ge2$ nodes independently of the particular network, with arbitrary finite local register dimensions, a universal guarantee of full singleton activation requires pairwise distinct node signatures. The minimum number of scalar modes for this guarantee is $\lceil\log_q r\rceil$ if zero scalars are allowed and $\lceil\log_{q-1}r\rceil$ if all scalars must be nonzero and $q>2$. Over the binary field, reversible scalar modes cannot give this universal guarantee for two or more nodes. A fixed network can require fewer modes.
\end{corollary}
\begin{proof}
Sufficiency was proved in Theorem~\ref{thm:actlinear}. If two distinct nodes share a signature, put $(c,a)\in\mathbb F_q^2$ at one and $b\in\mathbb F_q$ at the other, recording only $c$. Use the invertible update $c'=c+a+b$, $a'=a$, $b'=b$, with every other node inert and unrecorded. The original centralized predictive space is spanned by the rows of $c$ and $a+b$. This two-dimensional space is invariant under every scalar mode since the three active coordinates have identical scalar signatures. But the singleton closure requires the two independent rows $c,a$ at the first node and $b$ at the second, a total of three. Thus full activation fails even for an invertible original network. Counting the number of possible signatures yields necessity, including the binary nonzero-scalar obstruction. The modes are counted as distinct admissible transition options, not as ticks or experiments.
\end{proof}
```

## 4.4 — Approximate controlled predictive memory converse
Source lines 288–303.
Implementation route: Fresh initialization test for each independent basis functional; classical conditional MI/Fano, quantum Holevo with product encoding and side blocks fixed. Need actual entropy and density operator semantics. Preserve epsilon range, all local dimensions, centralized version and zero error.

```latex
\begin{theorem}[Approximate controlled predictive memory converse]\label{thm:activeapprox}
Take independent uniform initial local states in any finite-field controlled linear network. Suppose encoders initialize their memories before a test is selected, and the realization can reproduce the designated output of each chosen basis experiment for $\mathcal W_*$ with average symbol-error probability at most $\varepsilon\le1-1/q$. Each test is considered from a fresh initialization of the same encoding task, not from a shared unknown copy after other tests. Permit arbitrary subsequent centralized computation. For classical product encoders with local alphabet sizes $L_i$, even randomized with input-independent shared randomness available to the decoder,
\[
 \log_2 L_i\ \ge\ p_{*,i}[\log_2 q-h_2(\varepsilon)-\varepsilon\log_2(q-1)].
\]
For product quantum encodings of the classical states, with local Hilbert-space dimensions $d_i$ and no additional input-dependent side information or shared entanglement, the same bound holds with $d_i$ in place of $L_i$. A centralized encoder has the analogous bound with $w_*$ in place of $p_{*,i}$. A uniform-in-input transcript TV error bound implies the stipulated output error. At zero error these bounds recover the exact predictive minima. Under any singleton-separating scalar interface of Theorem~\ref{thm:actlinear}, $p_{*,i}=v_i$ and $w_*=\sum_i v_i$; in particular for binary states and fixed $\varepsilon<1/2$ the active record-only memory is at least $(1-h_2(\varepsilon))\sum_i v_i$ bits, and over $q>2$ the same $q$-ary bound holds even with reversible scalar modes.
\end{theorem}
\begin{proof}
Fix node $i$ and select experiments whose restricted rows form a basis of $P_{*,i}$. Their local evaluations are independent uniform $q$-ary symbols $U_1,\ldots,U_{p_{*,i}}$. Each full experiment output is $U_l$ plus a known function of the other initial blocks (and a known affine offset if applicable). For a lower bound give the decoder those other blocks, allowing it to subtract that function. In the classical randomized case condition on the shared seed $R$; the other inputs and their encodings carry no information about $U$ given the local encoding and $R$, by product initialization and independence. The decoder can therefore be viewed as a randomized estimator of $U_l$ from $M_i,R$ alone, by independently sampling the other inputs and their encodings and subtracting their contribution. Its average error is unchanged. Fano's inequality and data processing imply
\[
 H(U_l\mid M_i,R)\le h_2(\varepsilon)+\varepsilon\log_2(q-1).
\]
Conditional entropy subadditivity sums these bounds, and $I(U;M_i\mid R)\le\log_2 L_i$, giving the assertion. For private randomness use its independent local kernels; any input-independent correlated randomness may be included in $R$.

In the quantum case a decoder with access to $Q_i$ alone can independently sample the other inputs, prepare their product encodings, apply the original history-producing channel and subtract their known contribution from the output. This is a measurement on the initial local memory for each experiment, with the original average error. Fano and quantum data processing give the same bound for $H(U_l\mid Q_i)$ in the classical--quantum state. Strong subadditivity yields $H(U\mid Q_i)\le\sum_l H(U_l\mid Q_i)$, while the Holevo bound gives $I(U:Q_i)\le\log_2 d_i$. This is the standard random-access-code argument \cite{nayak}, with the accessible independent symbols supplied by controlled observability. For centralized memory choose the full independent basis word rows themselves. The exact local record and centralized realizations of Corollary~\ref{cor:controlledlinear} attain the zero-error bounds when the modes are locally implemented as specified; no general approximate achievability is claimed.
\end{proof}
```

## 5.1 — Persistent unbounded architecture overhead
Source lines 325–330.
Implementation route: Show displayed star A^4=I over binary field even k. Compute span of c,sum branches; all local P_i,V_i full via edge rows. Then 3.1–3.7. Include exact edge width.

```latex
\begin{theorem}[Persistent unbounded architecture overhead]\label{thm:fan}
The dynamics \eqref{eq:fanout} are invertible, with period dividing four. Every state is recurrent. Centralized predictive memory is exactly $2n$ bits, whereas every exact product self-projection needs $(k+1)n$ bits; the ratio is $(k+1)/2$ and $\Delta=(k-1)n=C_W(X\mid Y)$ under the uniform invariant law. Even a record-only predictor initialized by local encoders, with arbitrary subsequent centralized computation, needs $(k+1)n$ bits. Every non-self star edge requires $n$ bits per tick in the strong synchronous quotient model.
\end{theorem}
\begin{proof}
Let $u=\sum_j a_j$. The pair $(c,u)$ evolves as $(c+u,u)$, because $k$ is even. Its first two records determine it, and the pair ranges freely over $\F^{2n}$. This proves the central minimum. Two updates fix $c,u$ and add $u$ to each branch; four updates give the identity. Thus the full product domain is recurrent and the uniform law invariant. The first two records are $c$ and $c+u$. Holding other blocks fixed, varying any one local register changes at least one of those records injectively. No local encoder can merge two local values, even in the weak record-only model. Identity attains the distributed minimum; all non-self coupling blocks are identities, giving the edge bound. In the notation of Theorem~\ref{thm:decomp}, every $p_i=v_i=n$, so the dynamical closure cost vanishes and the entire overhead is conditional Wyner information.
\end{proof}
```

## 5.2 — Unbounded recurrent closure cost
Source lines 355–362.
Implementation route: Compute N^4=0 for arbitrary characteristic; binomial Frobenius A^(ell^ceil(log_ell 4))=I. Predictive span c,a+b; closure all rows using two-step pullback. Apply 3.1–3.7.

```latex
\begin{theorem}[Unbounded recurrent closure cost]\label{thm:cancel}
For \eqref{eq:cancel}, in field-symbol units the central, weak local, and strong local minima are $2n$, $3n$, and $(k+3)n$, respectively. Under the uniform invariant law the conditional Wyner information (base $q$) is $n$, and the dynamical closure cost is $kn$. The entire product domain is recurrent; the period divides $\ell^{\lceil\log_\ell 4\rceil}$. The ratio of strong to weak memory is unbounded at fixed $q,n$. Every non-self edge in the displayed graph requires $n$ field symbols per tick in the strong synchronous model.
\end{theorem}
\begin{proof}
Set $u=a+b$. Then $(c,u)'=(c+u,u)$ and $c,c'$ determine this pair. Both coordinates range freely. Hence $\mathcal W$ is spanned by the rows of $c$ and $a+b$, with block ranks $p_c=p_a=p_b=n$ and $p_{x_j}=0$. The weak minimum follows from Theorem~\ref{thm:decomp}. In the local closure, the rows of $c$ pull back to the full rows of $a$ and $b$ separately. Those of $a$ pull back to every $x_j$ separately. Thus every $V_i$ is the full local dual; Theorem~\ref{thm:local} gives the strong minimum. All non-self coupling maps are $I$ or $-I$, giving the edge bounds. Theorem~\ref{thm:decomp} now gives conditional Wyner information $3n-2n=n$ and closure cost $kn$.

Write the full linear map as $A=I+N$. For any vector $s$, $Ns=(a+b,\sum_jx_j,-\sum_jx_j,c,\ldots,c)$. Applying $N$ twice gives $(0,kc,-kc,u,\ldots,u)$ and three times gives $(0,ku,-ku,0,\ldots,0)$. Thus $N^4=0$. In characteristic $\ell$, $(I+N)^{\ell^r}=I+N^{\ell^r}$, and choosing $r=\lceil\log_\ell 4\rceil$ gives $\ell^r\ge4$, so the stated power is the identity. Uniformity is invariant and the recurrent domain is the entire product, not a correlated attractor. The bounds do not require $k$ to be nonzero in the field.
\end{proof}
```

## 5.3 — Proper compression with unbounded homomorphic overhead
Source lines 365–370.
Implementation route: Use linear coordinate change splitting local sum and dormant complementary coordinates; invertible lift acts identically there. Show exact ranks unchanged via direct-sum annihilator.

```latex
\begin{corollary}[Proper compression with unbounded homomorphic overhead]\label{cor:proper}
For every $q,n,k$ in Theorem~\ref{thm:cancel} and every integer $d\ge2$, there is an invertible finite linear network on the same nodes and graph, with $dn$ field symbols per node, in which the central, record-only local and homomorphic local minima are still $2n$, $3n$, and $(k+3)n$. Thus homomorphic compression saves a factor $d$ in local symbol memory while its extra cost over record reproduction remains $kn$.
\end{corollary}
\begin{proof}
At each node use $d$ vectors $r_{i,1},\ldots,r_{i,d}\in\mathbb F_q^n$, and set $y_i=\sum_{h=1}^d r_{i,h}$. Use invertible local coordinates $(y_i,h_i)$ where $h_i=(r_{i,2},\ldots,r_{i,d})$. Set $y'=Ay$ with $A$ the cancellation dynamics and set $h_i'=h_i+(y_i,\ldots,y_i)$ locally. Observe $y_c$. This is an invertible block-triangular linear map; every full state is recurrent. In original coordinates every vector contributes to $y_i$ and the private coordinates evolve by local feedback. The surjective maps $r_i\mapsto y_i$ give a strong product quotient with $(k+3)n$ symbols. For the reverse bound, the row-closure proof for the $y$ network lifts along these local surjections: all $y_i$ rows are forced because the induced updates are $A$, and no additional row is forced because their spans are already closed. Hence the strong minimum is exact. All record histories depend only on $y$; varying $y_c,y_a,y_b$ separately forces each of their $n$-symbol projections in any local initialization, and the record-only realization of Theorem~\ref{thm:cancel} attains $3n$. The central pair ranges freely as before. Under uniform full inputs the information and closure terms stay $n$ and $kn$. This is a lifted family, not a claim of a new independent cancellation mechanism.
\end{proof}
```

## 5.4 — Sharp block-error branch-memory obstruction
Source lines 372–377.
Implementation route: Fix all but one branch and all encoder/decoder seeds. Target uniform n-bit affine translate of remaining branch; at most 2^b_j correctly decoded inputs. Average; attain common prefix. Formalize finite success probability and seed law.

```latex
\begin{proposition}[Sharp block-error branch-memory obstruction]\label{prop:approx}
Under the uniform invariant law of \eqref{eq:fanout}, suppose the local initial encoders have at most $2^{b_j}$ possible values for branch $j$, with integer $b_j\in\{0,\ldots,n\}$. Any decoder (even centralized) predicting the next record has success probability at most $2^{\min_j b_j-n}$. This bound is attainable with the full $n$-bit central register and encoders storing a common $b=\min_j b_j$-bit prefix of each branch. The bound also holds with arbitrary shared or private randomness independent of the initial state, provided no other initial-state information is retained.
\end{proposition}
\begin{proof}
Fix all other original registers, all randomness, and a branch $j$. Its input remains uniform on $2^n$ values. For each of its at most $2^{b_j}$ encoded values, the decoder can be correct on at most one input, since $c'=c+\sum a_j$ is injective in that branch. Average over the conditioning and minimize over $j$. To attain the bound, retain $c$ and the same $b$ coordinates of each branch, compute those coordinates of $c'$, and use a fixed guess for the remaining $n-b$ coordinates of $u$. The guess is correct with probability $2^{b-n}$. The same retained data predict the complete record sequence with exactly that success probability, because the centralized evolution has period two.
\end{proof}
```

## 5.5 — Hamming prediction bounds
Source lines 380–385.
Implementation route: Per-branch conditional Fano/rate distortion: H(X_j|message) ≤ sum coordinate binary entropies ≤ n h2(D). Need exact prefix error calculation.

```latex
\begin{proposition}[Hamming prediction bounds]\label{prop:hamming}
In the uniform binary star, if the decoder predicts the next record with mean normalized Hamming error $D$, then $b_j\ge n[1-h_2(D)]$ for each branch whenever $0\le D\le1/2$. Retaining the same $b=\min_j b_j$ coordinates at all branches and the full center attains $D=(n-b)/(2n)$. The bounds need not coincide for finite $n$.
\end{proposition}
\begin{proof}
Give the decoder all other original registers and independent randomness. Its prediction of the next record translates to a prediction of $a_j$ with exactly the original coordinate errors. For uniform $a_j$, conditioning on this side information leaves entropy $n$. The message carries at most $b_j$ bits; hence the conditional entropy of $a_j$ given message and side information is at least $n-b_j$. Binary Fano coordinatewise, subadditivity, and concavity of $h_2$ bound this entropy above by $n h_2(D)$. The prefix scheme guesses independent fair remaining coordinates. This is a smooth distortion tradeoff rather than the block-success cliff.
\end{proof}
```

## 6.1 — Minimum finite stochastic product quotient
Source lines 390–395.
Implementation route: Define pushforward local kernels to classes, refine sender equivalence against every context/recipient/current class. Finite descending relation induction; stability implies all-context lumpability via coordinate replacement. Min class count and local independent product transition.

```latex
\begin{theorem}[Minimum finite stochastic product quotient]\label{thm:stochastic}
The refinement stabilizes at the coarsest feasible tuple of local partitions. Consequently the number of final classes at each node is its simultaneous minimum encoded alphabet size. This statement assumes full-product initialization and conditionally independent next-state kernels; it does not assert a local realization for arbitrary correlated noise.
\end{theorem}
\begin{proof}
Any feasible partitions refine the initial record partitions. If they refine the current tuple, equal feasible sender labels imply equal recipient distributions on the feasible recipient classes when other inputs are fixed. Aggregating classes implies equality on the current recipient classes. Thus every feasible partition refines the next tuple, by induction. At the fixed point, changing any one input within its class leaves the recipient distribution unchanged; changing inputs one at a time proves that the distribution depends only on the encoded incoming tuple. These distributions define the reduced kernels. Conditional independence gives the required product law. Each strict refinement increases the sum of class counts, bounded by the original state cardinalities. The fixed point is therefore feasible and minimal. Deterministic kernels are the special case of point masses; the linear theorem gives an explicit rank solution there. This is a product-constrained form of partition refinement, with standard antecedents in probabilistic bisimulation and partition algorithms \cite{ls,paige}.
\end{proof}
```

## 6.2 — Noise does not eliminate exact closure
Source lines 397–402.
Implementation route: Walsh character eigenvalue of Bernoulli convolution (1−2eta)^wt nonzero; recover original linear distinctions from record expectation. Strong quotient fibers propagate using invertibility of noise Fourier on finite distributions and refinement argument. Uniform invariant/positive transition support.

```latex
\begin{corollary}[Noise does not eliminate exact closure]\label{cor:noise}
In the binary family \eqref{eq:cancel}, add independent Bernoulli($\eta$) noise to every output bit of every local update, independently at each tick, with $0<\eta<1/2$. For deterministic initial encoders preserving the laws of record histories from each initial state, central and weak local cardinality minima are $2^{2n}$ and $2^{3n}$ (the latter is the product of the local alphabet sizes). The strong stochastic product quotient requires $2^{(k+3)n}$ joint encoded values (the product of the $k+3$ local alphabet sizes). Uniformity is invariant and all full states communicate in one tick.
\end{corollary}
\begin{proof}
The pair $(c,u)$ is still closed: $c'=c+u+\xi_c$, $u'=u+\xi_a+\xi_b$. Its first record is $c$, and the next record distribution identifies $c+u$, since the coordinate noise is not fair. Thus distinct pairs have distinct laws and all pairs occur. A weak local encoder must distinguish every $c,a,b$ by the same fixed-other-block argument. Storing these suffices even on the original graph: retain the $c$ update and replace the $a,b$ updates by independent noise increments, omitting the $x_j$ nodes' memory. For strong encoders the linear closure lower bound persists. If a linear functional $f$ is constant on a recipient's encoded fibers, equality of the next encoded laws implies equality of the expected sign $(-1)^{f(s_i')}$. This expectation is $(-1)^{f(As)_i}(1-2\eta)^{\mathrm{wt}(f)}$. The second factor is nonzero. Varying one sender with identical labels therefore implies equality of $fA_{ij}$ on its fibers. The original row-closure induction applies and forces full local alphabets. Identity attains the bound. Invertibility of $A$ preserves uniformity, and independent noise has positive probability on every bit pattern; every transition is positive.
\end{proof}
```

## 6.3 — Approximate one-step closure obstruction
Source lines 406–415.
Implementation route: Find one-step differing bit at a recipient whose encoder already injective; TV lower ≥ 1−2eta for differing Bernoulli means. Triangle to common encoded kernel and strict threshold; propagate injection c→a,b→branches.

```latex
\begin{proposition}[Approximate one-step closure obstruction]\label{prop:approxclosure}
In the binary cancellation family of Theorem~\ref{thm:cancel}, with independent output-bit noise of parameter $0\le\eta<1/2$, consider deterministic local encoders that retain the records exactly. Suppose a replacement kernel on the encoded state gives, from every microscopic initial state, a next encoded-state law within total variation $\varepsilon$ of the original pushed-forward law. If
\[
 \varepsilon<\frac{1-2\eta}{2},
\]
then every local encoder is injective. In particular the strong memory minimum remains $(k+3)n$ bits, even if the replacement update itself is allowed to be centralized or to use correlated randomness.
\end{proposition}
\begin{proof}
If two original states have identical full encoded labels, their next encoded-state laws are within $2\varepsilon$ of one another by the triangle inequality. Suppose a particular output coordinate of node $i$ is a function of its encoded label. Its next-bit law must then also be within $2\varepsilon$ for the two inputs. Vary only a single sender $j$ among inputs with the same label. If the relevant noiseless output bit differs, the two noisy Bernoulli laws have distance $1-2\eta$, contradicting the strict bound. Thus every individual pullback of that output coordinate is constant on the sender fibers. All record coordinates of $c$ are initially functions of its label; their pullbacks force each coordinate of $a,b$, and those of $a$ force each coordinate of every $x_j$. This gives injectivity at every node. Identity with the original noisy kernel attains the bound.
\end{proof}
```

## 6.4 — Quantum memory dimension for exact product encoding
Source lines 420–425.
Implementation route: Product density operators, trace distance multiplicative equality when other factors same; local record perfect discrimination implies orthogonality. Backward path contraction propagates orthogonality to any pair distinguished by V_i; pairwise orthogonal support dimension count, classical attaining code.

```latex
\begin{theorem}[Quantum memory dimension for exact product encoding]\label{thm:qmem}
Every such realization has $\dim H_i\ge q^{v_i}$ for each $i$. Orthogonal encodings of the classical minimum attain these dimensions. Thus replacing local classical memory by nonorthogonal quantum states cannot lower the exact product memory dimension for these classical dynamics under the stated encoded-state evolution condition.
\end{theorem}
\begin{proof}
Define $U_i$ as the linear functionals $f$ for which any two inputs with unequal $f$ values have quantum encodings with orthogonal supports. This is a vector subspace: if $(f+g)(x)\ne(f+g)(y)$ then at least one of $f,g$ differs; scalar multiplication is immediate. Exact record decoding implies $\operatorname{row}(C_i)\subset U_i$. Suppose $f\in U_i$ and $fA_{ij}(x_j-y_j)\ne0$. Initialize the two complete states with all other blocks identical. The next recipient-$i$ states have orthogonal supports. Their trace distance (one half the trace norm) is one. The joint update followed by partial trace is a channel, so contractivity forces initial joint trace distance one. Tensoring with the same normalized states leaves trace distance unchanged, hence the two sender encodings have orthogonal supports. This proves $fA_{ij}\in U_j$ and yields $V_j\subseteq U_j$ by closure. Choose one representative for each distinct $B_jx_j$. Any two such representatives differ under some row of $B_j$, hence their density matrices have pairwise orthogonal nonzero supports. There are $q^{v_j}$ representatives; the dimension bound follows. Orthogonal basis labels with classical updates give achievability, using channels that read basis labels and prepare the updated labels. No conclusion is asserted for general entangled quantum initial encodings, approximate evolution, or quantum underlying dynamics.
\end{proof}
```

## 6.5 — Quantum memory for exact record reproduction
Source lines 428–433.
Implementation route: Contextual distinguishing word implies perfect discrimination by record measurement on product states; data-processing contraction; dimensions cardinal lower via orthogonal supports. Attaining weak classical implementation and controlled analogue.

```latex
\begin{corollary}[Quantum memory for exact record reproduction]\label{cor:qweak}
For the deterministic finite-field linear network, replace the encoded-state evolution requirement of Theorem~\ref{thm:qmem} by exact reproduction of every joint record history from product initial states $\bigotimes_i\rho_i(x_i)$. Allow arbitrary subsequent quantum channels and record measurements, with no additional initial-state information. Then $\dim H_i\ge q^{p_i}$ for every node, with simultaneous equality attainable by the classical record-only realization. The same claim holds for universal controlled reproduction with $p_i$ replaced by $\dim P_{*,i}$.
\end{corollary}
\begin{proof}
Take representatives of distinct local predictive labels and fix all other initial states. For any two different representatives, a finite deterministic record history distinguishes them (for the controlled model choose a witnessing action word). The common finite history-producing quantum process is a channel to a classical record register, with disjoint deterministic outputs. Contractivity of trace distance gives orthogonal joint input supports, hence orthogonal local supports by the product initialization. The number of labels is $q^{p_i}$, or the corresponding controlled cardinality. Classical orthogonal encodings of the weak realization attain the dimensions on the original graph.
\end{proof}
```

## 7.1 — Nonuniform independent-input information identity
Source lines 445–454.
Implementation route: Independent arbitrary laws: given Z, private block laws independent and Y function of Z. Each fiber product generator fixes Z by linear rectangle argument. Conditional MI sandwich, H(Z|Y)=sum H(Z_i)−H(Y). Distinguish entropy rate vs width.

```latex
\begin{proposition}[Nonuniform independent-input information identity]\label{prop:entropy}
Let $X_i$ be independent, with arbitrary laws on their finite-field blocks; no uniformity or full-support assumption is required for the information identity. Let $Z_i=Q_iX_i$ be the minimum local predictive labels of Corollary~\ref{cor:recordlinear}, let $Z=(Z_i)_i$, and let $Y=BX$ be the centralized predictive label. Then, using the same logarithm base throughout,
\[
 C_W(X\mid Y)=H(Z\mid Y)=\sum_i H(Z_i)-H(Y).
\]
For full-support input laws these are entropies of the minimal exact labels on the full domain. In independent repetitions, they are the limiting separate lossless label-coding rates minus the centralized lossless label-coding rate; the statement does not identify them with synchronous worst-case memory widths.
\end{proposition}
\begin{proof}
The fibers of $Z$ are exactly the cosets of $K_{\rm priv}=\bigoplus_i P_i^\perp$, and $Y$ is a function of $Z$. Thus the preceding support argument with $L=Z$ gives $C_W(X\mid Y)=H(Z\mid Y)+C_W(X\mid Z)$. Independence of $X_i$ implies independence conditional on the separate local functions $Z_i$: each positive-probability conditional law factors into the corresponding local conditional laws. Hence $C_W(X\mid Z)=0$. Independence also gives $H(Z)=\sum_i H(Z_i)$, proving the identity. For the coding interpretation, separate prefix codes for blocks of independent repetitions approach $H(Z_i)$ per repetition, and a prefix code for $Y$ approaches $H(Y)$; the entropy lower bound applies in each case. These are codes for the labels, not a claim of optimal distributed coding with arbitrary joint decoding or vanishing error.
\end{proof}
```

## 7.2 — Rectangle criterion for the information identity
Source lines 464–475.
Implementation route: For arbitrary independent product source and deterministic Y=F(Z), lift every conditional product generator of Z using product conditional law of X|Z; reverse via coordinate map. Conditional CW≤H(Z|Y) attained by Z. Strict inequality iff positive-mass rectangle with >1 point: subtract small product law and mix remaining point masses, positive conditional private entropy.

```latex
\begin{theorem}[Rectangle criterion for the information identity]\label{thm:rect}
Under these assumptions
\[
 C_W(X\mid Y)=C_W(Z\mid Y)\le H(Z\mid Y)=\sum_i H(Z_i)-H(Y).
\]
Equality holds if and only if, for every positive-probability $y$, every nonempty Cartesian rectangle in the conditional support of $Z\mid Y=y$ consists of a single point. Equivalently, no two distinct supported label tuples with the same $y$ differ in only one coordinate. The criterion applies to the actual positive-probability label support; it does not require full-support original inputs.
\end{theorem}
\begin{proof}
Applying the local maps $X_i\mapsto Z_i$ to any conditional product generator for $X$ preserves conditional independence and cannot increase its information objective. Conversely any generator of $Z$ conditional on $Y$ can be lifted by drawing each $X_i$ from its original local conditional law given $Z_i$, independently of all other variables. Independence of the original inputs and $Y=f(Z)$ ensure this is exactly the original joint law of $(X,Y)$. Its information objective equals that of the generator for $Z$, since the generator is independent of $X$ given $Z,Y$ and $Z$ is a function of $X$. This proves equality of the two Wyner infima. Taking $Z$ itself as generator proves the upper bound, and entropy chain rule plus independence proves the last identity.

If every supported rectangle is a singleton, every positive-weight conditional product component is a point mass, so every feasible generator reveals $Z$ given $Y$; the upper bound is attained as equality. Conversely, a nonsingleton rectangle contains two points differing only in one coordinate. Give a product distribution on that pair positive mixing weight small enough to be dominated by the original conditional law on the two points. Complete the mixture by point masses for the residual law. The new component has positive conditional entropy, strictly decreasing the Wyner objective below $H(Z\mid Y)$. Averaging over the positive-probability $y$ proves strict inequality. This argument also shows the equivalence of the two rectangle conditions.
\end{proof}
```

## 7.3 — Vanishing common information and unbounded nonlinear overhead
Source lines 482–500.
Implementation route: Enumerate b=0,1,a=0/nonzero; for ba≠0 singleton (a,b); for ba=0 support cross with common atom, prove optimal product decomposition and entropy maximum analytically, not by finite sample; derive both closed forms and limits. See check_prop_7_3.py.

```latex
\begin{proposition}[Vanishing common information and unbounded nonlinear overhead]\label{prop:rectgap}
Let $n\ge1$, $c,a\in\mathbb F_2^n$ and $b\in\mathbb F_2$ be separate nodes with update $c'=c+ba$, $a'=a$, $b'=b$, and output $c$. Under independent uniform inputs the map is invertible of period dividing two, the local predictive labels are the full $c,a,b$, and the centralized label is $(c,ba)$. Put $s=2^{-n}$. In bits the exact values are
\begin{align*}
 H(Z\mid Y)&=n/2+\frac{1+s}{2}h_2\!\left(\frac{s}{1+s}\right),\\
 C_W(X\mid Y)&=\tfrac12 h_2(s).
\end{align*}
Hence the rectangle defect grows as $n/2+o(1)$ while conditional Wyner information tends to zero. The strong and weak local alphabets coincide, so no dynamical closure overhead is needed for this separation.
\end{proposition}
\begin{proof}
The first two records determine $c,ba$, which determine the entire record sequence. Different $a$ values are distinguished in the context $b=1$, and different $b$ values by choosing $a\ne0$. The center is recorded directly. Thus the local labels are injective and identity is already the minimum strong quotient. Applying the update twice returns every state. The entropy difference is $H(a,b\mid ba)=H(b\mid ba)+H(a\mid b,ba)$. The second term is $n/2$ and the first is $(1+s)h_2(s/(1+s))/2$, since $b=1$ is forced when $ba\ne0$ and has probability $s/(1+s)$ conditional on $ba=0$.

For the Wyner value the center is fixed conditional on $Y$, and any nonzero $ba$ fixes both other inputs. On the fiber $ba=0$, compress $a$ to the indicator $e=\mathbf1_{a\ne0}$. Its conditional law with $b$ has three atoms $(0,0),(1,0),(0,1)$ of probabilities $p_0=s/(1+s)$, $p_A=(1-s)/(1+s)$ and $p_B=s/(1+s)$. The conditional common information of $(a,b)$ equals that of $(e,b)$: data processing gives one inequality, and a generator for $(e,b)$ lifts by independently drawing $a$ from its conditional law given $e$ (uniform on nonzero vectors when $e=1$, fixed otherwise). This lift has the same information objective.

Every product component supported on the three atoms lies on one of the two arms $b=0$ or $e=0$. Its conditional joint entropy is exactly the entropy of its intersection indicator $J=\mathbf1_{(e,b)=(0,0)}$, since there are at most two supported points on an arm. Averaging and entropy concavity bound the conditional entropy of $(e,b)$ given any generator by $h_2(p_0)$. The bound is attained: choose the arms with probabilities $p_A/(1-p_0)$ and $p_B/(1-p_0)$, and on each arm use intersection probability $p_0$ and endpoint probability $1-p_0$. This mixture has exactly the required law, each component is a product, and its conditional entropy is $h_2(p_0)$. Thus the conditional Wyner information on this fiber is
\[
 H(p_0,p_A,p_B)-h_2(p_0)=(1-p_0)h_2\!\left(\frac{p_B}{1-p_0}\right).
\]
Multiply by $\Pr(ba=0)=(1+s)/2$ to get $h_2(s)/2$. Both entropy corrections tend to zero as $n\to\infty$, proving the claimed separation.
\end{proof}
```

## 8.1 — Embedded digital realization
Source lines 507–516.
Implementation route: From 3.8 deterministic local quotient plus unchanged finite controller registers; induct tick state and action history, preserve all policies on one reduced plant; include controller storage and local actions.

```latex
\begin{corollary}[Embedded digital realization]\label{thm:embeddedsimulation}
Let $M$ be a finite deterministic controlled network of Section~\ref{sec:controlled}, with local records and full-product initialization. Equip each node with a finite controller register $g_i\in G_i$ and a fixed local deterministic rule
\[
 (a_i,g_i')=\phi_i(g_i,o_i(s_i)).
\]
The action is used in the next transition of $M$. There is a finite digital replacement on the same graph that retains the controller registers, reproduces the entire joint sequence of records, actions and controller states from every initial state, and uses only the minimum record-only local alphabets of Theorem~\ref{thm:controlled} for the plant part of the state. One and the same reduced plant works for every such finite controller; the minimum refers to universality over open-loop actions, not a separately optimized single controller. In a controlled linear network the plant memory minima are those of Corollary~\ref{cor:controlledlinear}. Controller registers are charged in addition, and no external action selector or retained microscopic copy is needed for the closed computational model.
\end{corollary}
\begin{proof}
Choose the exact controlled local realization of Theorem~\ref{thm:controlled}, initialized by its local contextual labels. Retain $g_i$ and use the identical rule $\phi_i$ at every node. Equality of all fixed-word record histories implies equality of the feedback histories: starting from the same controller registers, matching current records determine matching actions and next controller registers. Induction on prefixes, using the fixed-word equivalence for the action prefix so obtained, gives equality at all times, jointly across nodes. Each finite local transition, record map and controller rule can be represented by a Boolean circuit (for example by its finite truth table) on binary encodings of its finite alphabets. The registers and circuits, together with the original allowed edge transfers, give a digital execution with no oracle calls. For fixed-width binary storage the controller cost is $\sum_i\lceil\log_2|G_i|\rceil$ bits, with any additional persistent execution registers charged separately. For linear plants the direct reduced matrices in Corollary~\ref{cor:recordlinear} give an explicit per-tick arithmetic circuit of size $O(\sum_{ij}p_ip_j)$ for the plant updates (plus affine offsets and communication); no microscopic representative is needed online. In general finite plants, truth tables can instead grow exponentially in the incoming label width. No minimum circuit size, transient workspace, or physical execution time is claimed. For the universal plant requirement the lower bound follows by the contextual distinguishability argument of Theorem~\ref{thm:controlled} with the controller removed or fixed to open-loop action selection; the stronger claim of optimality for an arbitrary fixed closed controller is not needed.
\end{proof}
```

## 8.2 — Reversible cancellation and exact interface-dependent memory
Source lines 536–565.
Implementation route: Represent actual c,a,b,x and cyclic shift; explicit inverse for fixed action triple including g,w,u. Compute passive, cancellation-breaking and fully active predictive spans and local pullback closure; witness recovery from action sequences. Then 3.9/3.7.

```latex
\begin{proposition}[Reversible cancellation and exact interface-dependent memory]\label{prop:embeddedworlds}
For every $L\ge2$, consider four local registers $c,a,b\in\F$ and $x\in\F^L$, with sole plant record $c$. Let $\Sigma$ be the cyclic shift with $\Sigma e_j=e_{j+1}$ (indices modulo $L$). The actions $w,g\in\F$ act at the center, and $u\in\F$ at the $b$ node. The action $g$ selectively suppresses the contribution from the existing $b\to c$ edge; it is not a direct read of a microscopic register. The updates are
\begin{equation}\label{eq:rotatingcancellation}
\begin{aligned}
 c'&=c+a+(1-g)b+w,& a'&=a+x_1,\\
 b'&=b+(1-u)x_1,& x'&=\Sigma x+ce_1.
\end{aligned}
\end{equation}
All operations are binary; each fixed action triple gives a permutation of the full $2^{L+3}$-state space. For three nested interfaces, always allowing arbitrary $w$, the exact universal plant-memory minima, in bits, are
\begin{center}
\begin{tabular}{lrrr}\toprule
Interface & Centralized & Local records & Homomorphic\\\midrule
Restricted ($u=g=0$) & $2$ & $3$ & $L+3$\\
Cancellation-breaking ($g=0$) & $L+2$ & $L+3$ & $L+3$\\
Fully active & $L+3$ & $L+3$ & $L+3$\\\bottomrule
\end{tabular}
\end{center}
The restricted record-only realization uses the same three-bit plant for every $L$; it preserves all feedback histories under the restricted actions. Hidden state changes the actual intermediate registers, receives feedback, and becomes observable under the expanded interface. Under uniform initial states the conditional Wyner and closure overheads are respectively $(1,L)$, $(1,0)$ and $(0,0)$. Thus the cancellation-breaking interface activates the original dynamical closure term in centralized predictive memory, and the fully active interface activates the remaining distributed overhead as well.
\end{proposition}
\begin{proof}
Since $L\ge2$, $x'_2=x_1$. Given the next state and fixed actions, recover $a=a'+x'_2$ and $b=b'+(1-u)x'_2$, then $c=c'+a+(1-g)b+w$ and $x=\Sigma^{-1}(x'+ce_1)$. This gives the inverse and proves recurrence under every fixed action triple (not necessarily under a feedback-dependent choice). Put $v=a+b$. When $g=0$, $c'=c+v+w$ and $v'=v+ux_1$.

For $u=g=0$, $v$ is constant. The first two records determine $(c,v)$ when $w$ is known; this pair suffices for every subsequent action word. The centralized predictive rank is two. Fixing the other initial blocks distinguishes both values of each of $c,a,b$ but no values of $x$. Hence the minimum separate labels are $c,a,b$. On the original graph keep $a,b$ frozen and omit $x$; update $c$ by $c+a+b+w$. The replacement does not preserve the original intermediate values of $a,b$; it preserves their observable consequences. The original $a,b$ each receive $x_1$, while $x$ receives $c$. The individual contributions to $a,b$ are not absent or dynamically inert; they cancel in the output. For the strong quotient the record row of $c$ forces the rows of $a,b$, which force the row of $x_1$. Pullback through $\Sigma$ forces every row of $x$. Theorem~\ref{thm:local}, or the affine extension in Corollary~\ref{cor:controlledlinear}, gives the full $L+3$ bits. The weak realization is identical for all $L$, even under arbitrary common record-driven $w$.

For the cancellation-breaking interface ($g=0$), $(c,v,x)$ is a closed centralized state. With $u_t=1$ and any known $w_t$, the records obey
\begin{equation}\label{eq:secondrecord}
 x_1(t)=c(t+2)+c(t)+w_t+w_{t+1}.
\end{equation}
The $L$ successive values of $x_1(t)$ for $0\le t<L$, after subtraction of the known feedback terms, give every coordinate of $x(0)$, since $\Sigma$ cycles the coordinates. The first two records also give $c(0),v(0)$. Consequently the centralized predictive rank is $L+2$. The local restrictions distinguish all values of every block, so the weak and strong minima both equal the original $L+3$ bits. The two choices of $a,b$ with fixed sum cannot be distinguished while $g=0$. For the fully active interface, first take $g=0$, $u=1$ for the first $L$ ticks and $u=0$ on tick $L$. By time $L+1$ the initial $c,v,x$ are known. Set $g_{L+1}=1$ and read $c(L+2)$. This determines $a(L+1)=c(L+2)+c(L+1)+w_{L+1}$. The known rotation and feedback give every $x_1(t)$ for $t\le L$, so $a(0)=a(L+1)+\sum_{t=0}^{L}x_1(t)$ and $b(0)=v(0)+a(0)$. Thus the full initial state is recoverable, forcing all three memory minima to be $L+3$. The uniform-law information claims follow from Theorem~\ref{thm:decomp} and Corollary~\ref{cor:controlledlinear}.
\end{proof}
```

## 8.3 — Exact single-trajectory information activation
Source lines 569–595.
Implementation route: Unroll x_t=Sigma^t x0+feedback offset, s_t=a_t+b_t, g=0. Subtract known record increments, extract selected distinct x coordinates from second differences. Exact adaptive transcript fiber using action determinism, count free coordinates, uniform posterior, entropy, sharp budget and schedule.

```latex
\begin{theorem}[Exact single-trajectory information activation]\label{thm:trajectory}
In \eqref{eq:rotatingcancellation}, restrict $g_t=0$ throughout and let the full initial plant state be independent and uniform. Consider $\tau\ge1$ transitions and records $c(0),\ldots,c(\tau)$. A deterministic causal policy chooses $w_t,u_t$ using only the past and current record and its known initial controller state. Allow independent policy randomness by conditioning on its seed. For a feasible transcript $h$ of records and actions, define
\[
 d(h)=\left|\{t\bmod L:0\le t\le \tau-2,\ u_t(h)=1\}\right|.
\]
Then the posterior of $x(0)$ is uniform on a coordinate subcube with exactly $L-d(h)$ free coordinates. The full initial plant-state posterior has $2^{L+1-d(h)}$ equiprobable possibilities. In particular,
\begin{equation}\label{eq:trajectoryinfo}
 H(x(0)\mid h)=L-d(h),\qquad
 I(x(0);\mathsf H_\tau\mid R)=\mathbb E[d(\mathsf H_\tau)],
\end{equation}
where $R$ is the independent seed, and $\mathsf H_\tau$ is the transcript. If at most $B$ activation commands $u_t=1$ may be used on any trajectory, the exact optimal success probability for guessing the entire original microscopic register from the transcript is
\[
 \boxed{2^{\min\{B,L,\tau-1\}-L}.}
\]
In particular, exact recovery requires at least $L$ activation commands and $L+1$ transitions, and both requirements are simultaneously attainable on one uninterrupted trajectory. There are no fresh-copy experiments.
\end{theorem}
\begin{proof}
Given a feasible transcript, the initial $c(0)$ and $v(0)=c(1)+c(0)+w_0$ are fixed. For every $0\le t\le \tau-2$,
\[
 c(t+2)+c(t)+w_t+w_{t+1}=u_t x_1(t).
\]
The rotation equation gives $x(t)=\Sigma^t x(0)+\sum_{j<t} \Sigma^{t-1-j}c(j)e_1$. All terms in the sum are known from the transcript. Each activation $u_t=1$ therefore fixes exactly one original coordinate, determined by the residue $t\bmod L$; repeats fix the same coordinate. A nonactivation imposes no new condition on $x(0)$. Feasibility ensures consistency of repeated coordinates.

Conversely any initial state with the indicated $c(0),v(0)$ and fixed microscopic coordinates produces the transcript: induct on ticks using the rotation equation and the second-record identity. The policy selects the recorded actions whenever the preceding records agree, so no hidden selection constraint is introduced. Exactly two pairs $(a(0),b(0))$ have the given sum, independently of the remaining $L-d(h)$ microscopic coordinates. Conditioning on a fixed independent policy seed, uniformity of the original input makes the entire fiber uniform. This proves the posterior statements and the mutual-information formula by averaging over transcripts and seeds. Here $H(x(0)\mid h)$ denotes the entropy conditional on that transcript and, for randomized policies, the fixed seed.

The optimal conditional block-success probability is $2^{d(h)-L}$. Since $d(h)\le\min(B,L,\tau-1)$, no policy can exceed the displayed bound. Set $u_t=1$ on the first $\min(B,L,\tau-1)$ ticks and zero elsewhere, and take $w_t=0$. The useful activated residues are then all distinct, giving equality with deterministic guessing of the remaining independent fair coordinates. The last activation must have two subsequent records available; the first $L$ activations produce these by time $L+1$. The proof charges activation commands and transition ticks, not an external oracle or new copies. An observer storing recovered coordinates must also pay for that controller memory; the result is about information in its complete transcript, not free retention of an unbounded history.
\end{proof}
```

## 8.4 — Sharp full-state activation on one trajectory
Source lines 601–627.
Implementation route: Use actual D_h rows, unroll branch recurrences and known offsets; prove both directions affine fiber for causal transcripts. Rank-nullity and projected-fiber dimension r−r_b. Base first row rank1; each charged event can add at most one rank, using row-difference decomposition. Explicit L-u, idle, g schedule reaches bound and all partial budgets/horizons; count posterior and average.

```latex
\begin{theorem}[Sharp full-state activation on one trajectory]\label{thm:fullactivation}
Use the fully active network \eqref{eq:rotatingcancellation}, a uniform initial plant state, and $\tau\ge1$ transitions. A causal policy chooses $w_t,u_t,g_t$ from the record history, with independent policy randomness conditioned on its seed. For a feasible transcript $h$, let $j(t)$ be the unique coordinate index for which $(\Sigma^t x(0))_1=x_{j(t)}(0)$. Define the $\tau\times(L+2)$ binary matrix $D_h$ by rows
\[
 d_t=\left(1,\ 1-g_t,\ \sum_{s<t}\big[1+(1-g_t)(1-u_s)\big]e_{j(s)}^\top\right),\quad 0\le t<\tau.
\]
Let $r(h)=\rk D_h$ and $r_b(h)$ be the rank of its first two columns. The posterior of the full plant state $X(0)=(c(0),a(0),b(0),x(0))$ is uniform on an affine space, with
\begin{align*}
 H(X(0)\mid h)&=L+2-r(h),\\
 H(x(0)\mid h)&=L-r(h)+r_b(h),\\
 H(a(0),b(0)\mid x(0),h)&=2-r_b(h).
\end{align*}
In particular $I(X(0);\mathsf H_\tau\mid R)=1+\mathbb E[r(\mathsf H_\tau)]$, where $R$ is the independent seed. Charge each nonzero $u_t$ and $g_t$ one intervention, while $w$ is unrestricted. If the sum of these intervention charges is at most $B$ on every trajectory, the exact optimal full-state guessing probability is
\[
 \boxed{P_{\rm guess}^*(L,\tau,B)=2^{\min\{B,L+1,\tau-1\}-(L+1)}.}
\]
Hence exact full-state recovery is possible if and only if $B\ge L+1$ and $\tau\ge L+2$. It is achieved by $L$ successive $u$ activations followed by one $g$ intervention, with no restart and no direct microscopic read.
\end{theorem}
\begin{proof}
The transcript fixes $c(0)$. Write $x_1(t)=x_{j(t)}(0)+\kappa_t$, where $\kappa_t$ is computed from the already recorded center feedback by the rotation equation. The branch recursions give
\[
 a(t)=a(0)+\sum_{s<t}x_1(s),\qquad
 b(t)=b(0)+\sum_{s<t}(1-u_s)x_1(s).
\]
Substituting these expressions into $c(t+1)+c(t)+w_t=a(t)+(1-g_t)b(t)$ and subtracting the known offsets yields exactly the linear equations with rows $d_t$. Conversely, any initial state satisfying the equations and the recorded $c(0)$ generates the transcript: induction on time gives the same center record, the same policy actions, and the same known offsets. Conditional on a fixed seed and a feasible transcript, the uniform prior is therefore uniform on this affine solution set. Its dimension is $L+2-r$. For each feasible microscopic vector the branch fiber has dimension $2-r_b$; the projection onto the microscopic register consequently has dimension $L-r+r_b$ and is uniform. Averaging the full-state entropy yields the mutual-information identity.

The rank is at most $\tau$ and $L+2$. For ticks with $g_t=0$, the row is $(1,1,\sum_{s<t}u_s e_{j(s)}^\top)$, lying in the span of the single row $(1,1,0)$ and one coordinate row for each nonzero $u_s$. Each tick with $g_t=1$ contributes at most one additional rank. Hence $r(h)\le1+B$, even for adaptive policies. The posterior success of any decoder is at most $2^{r(h)-(L+2)}$. If $k=\min(B,L+1,\tau-1)\le L$, set $g=0$ and use $u_t=1$ on the first $k$ ticks, with all other activations zero. Theorem~\ref{thm:trajectory} gives rank $1+k$ and attains the bound by guessing the unfixed initial bits. If $k=L+1$, use the schedule in Proposition~\ref{prop:embeddedworlds}: $L$ successive $u$ activations, a tick with both gates off, then one $g$ intervention. It recovers both branch bits and all microscopic coordinates and attains rank $L+2$. Extra time may be spent with both gates off. This proves the optimality claim for all budgets and horizons.
\end{proof}
```

