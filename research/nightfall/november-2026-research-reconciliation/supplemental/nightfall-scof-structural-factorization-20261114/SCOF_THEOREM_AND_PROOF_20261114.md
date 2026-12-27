# Source-Compatible Ownership Factorization (SCOF)
## A structural replacement for Boolean root-influence bounds on finite product spaces

**NIGHTFALL research memorandum — version 1.0, 14 November 2026**  
**Claim status:** Complete author-analytic proof below; finite independent consistency checks passed; not separately Lean-formalized as an abstract factorization theorem, independently human-refereed, or certified historically novel.  
**Relation to existing repository:** Extracts and independently reconstructs the mechanism behind the strict source-only finite common-alphabet Q2 theorem in PR #479 (Lean 4.36.0-rc2, strict run 43611982294). This note additionally states the analytic result on **heterogeneous finite alphabets**, which that exact Lean receipt does not cover.

## 0. Research contract

**Objective.** Replace the false inequality `sum_i sqrt(I_i(f)) <= C ||f||_infty` on arbitrary products by a source-preserving, independently checkable ownership/factorization of degree-two interaction energies.

**Feasible set.** A finite index set `D`, independent finite probability spaces `(Omega_i, mu_i)` with possibly different alphabets and zero-probability atoms; a real-valued `f` bounded by `B` on the product **support**; Efron–Stein degree at most 2 relative to that same product law. If `f` is only degree 2 almost surely, all arguments work on the positive-probability support. No positive lower bound on atoms.

**Prior art examined.** Aaronson et al. CCC 2016 (quadratic Grothendieck/decoupling); Bansal–Sinha–de Wolf CCC 2022 (completely bounded block multilinear influence); Escudero Gutiérrez 2023 (root-influence/cb inequality); Briët–Escudero Gutiérrez–Gribling 2024 (bilinear Grothendieck characterization); classical Markov polynomial derivative inequality (our degree-two argument uses only an elementary exact three-point identity). Reference URLs in §8. These are comparison targets, **not** an exhaustive operator-ideal priority search.

**Best established bound.** This proof gives `V <= 16(1+sqrt(3)) B sqrt(M)` and a stronger *structural* factorization certificate; its square is the already-compiled coefficient. It makes no claim of coefficient improvement or an original scalar Q2 inequality.

**Audit and stop rule.** An exact rational independent finite checker reconstructs ANOVA and resampling influences from original distributions, enumerates matchings, and verifies fourth moments, edge ownership and the switching identity. It tests degenerate, skew, zero-atom, heterogeneous-alphabet, categorical-star and deterministic-random Q2 examples. A universal proof does not follow from finite testing; the mathematical proof is written in §§2–6 and remains subject to external adversarial review.

## 1. Definitions and exact statement

Let `X=(X_i)_{i in D}` have law `mu=otimes_i mu_i`; define

- `m=E f`;
- `h_i(a)=E[f|X_i=a]-m`;
- `h_ij(a,b)=E[f|X_i=a,X_j=b]-E[f|X_i=a]-E[f|X_j=b]+m` for distinct `i,j`;
- `H_i=L2(Omega_i,mu_i)` (support quotient) and `E_ij=E h_ij(X_i,X_j)^2`;
- `I_i(f)=E_{X_-i} Var_{X_i}(f(X))=(1/2) E(f(X)-f(X^(i)))^2` using a **fresh original-law redraw**;
- `V=Var(f)` and `M=max_i I_i(f)` (for `D=empty`, take `M=0`).

Degree at most two means `f(X)=m+sum_i h_i(X_i)+sum_{i<j} h_ij(X_i,X_j)` almost surely, with all component kernels centered in each of their active coordinates.

**Theorem (SCOF, finite independent sources).** For `|f|<=B` on the support, one can construct:

1. An *original-coordinate* owner `o({i,j}) in {i,j}` for every pair, with sets `N_i={j != i: o({i,j})=i}`;
2. Source-derived nonnegative amplitude costs `c_i` with `sum_i c_i <= 8B` and `|h_ij(a,b)| <= c_{o({i,j})}` for all supported `(a,b)`;
3. Actual Hilbert-valued neighbor sums `G_i(X_Ni)(a)=sum_{j in N_i} h_ij(a,X_j)` and quantities
   `s_i=E||G_i||_{H_i}^2`, `z_i=E||G_i||_{H_i}`;
4. Original singleton norms `a_i=||h_i||_{H_i}` and original centered-section budget
   `u_i=E_{X_-i} ||a -> f(a,X_-i)-E_{t~mu_i}f(t,X_-i)||_{H_i}`.

They simultaneously satisfy

    (I)    V = sum_i a_i^2 + sum_i s_i,
    (II)   s_i = sum_{j in N_i} E_ij <= I_i(f) <= M,
    (III)  sum_i u_i <= 8B;   a_i <= u_i;   z_i <= u_i+a_i,
    (IV)   sum_i c_i <= 8B;
    (V)    s_i <= z_i sqrt(3 s_i+c_i^2)
                <= z_i (sqrt(3M)+c_i),
           z_i <= sqrt(s_i) <= sqrt(M).

Consequently the **source-compatible factorization certificate**

    F_SCOF = sum_i a_i + sum_i c_i + sqrt(3) sum_i z_i

satisfies the nontrivial pair of bounds

    V <= sqrt(M) F_SCOF <= 16 (1+sqrt(3)) B sqrt(M),

and hence

    V^2 <= 256 (1+sqrt(3))^2 B^2 max_i I_i(f).

There is no Boolean encoding, surrogate product law, hidden atom floor, or dimension/alphabet-size factor.

**More general certificate form.** Whenever an original-source owner assignment has `W=sum_i c_i` and `U=sum_i u_i`, with `A=sum_i a_i<=U`, the identical proof yields

    V <= sqrt(M) [ W + A + sqrt(3)(U+A) ]
      = sqrt(M) [W+sqrt(3)U+(1+sqrt(3))A].

The exact quantities `W,U,A` are inspectable and may be much smaller than their universal budgets.

## 2. Source-section budget from a three-point switching identity

Fix any supported full state `x` and any supported alternatives `y=(y_i)`.
Independently choose coordinate `i` from `x_i` with probability `t` and `y_i` with probability `1-t`, and call the resulting state `Z_t`. Since every ANOVA summand depends on at most two coordinate labels,

    P_{x,y}(t) = E f(Z_t)

is a polynomial of degree <=2 in `t`. It is bounded in absolute value by `B` on `[0,1]`.

For any quadratic polynomial, the exact interpolation identity is

    P'(1) = 3P(1)-4P(1/2)+P(0).

Differentiating the switching expectation at `t=1` gives

    sum_i [ f(x)-f(x with the ith symbol replaced by y_i) ]
      = 3 f(x) - 4 E f(Z_1/2) + f(y).

The right-hand side has absolute value at most `8B` — **without invoking any approximation theorem**.

At each supported `x`, independently choose `y_i^+` maximizing `f(x with Xi=a)` and `y_i^-` minimizing it, with other x-coordinates held fixed. Put

    osc_i(x_-i)=max_a f(x_-i,a)-min_a f(x_-i,a).

For the choices `y^+` and `y^-`, the two switch derivatives are nonpositive and nonnegative, respectively. Subtracting them gives

    sum_i osc_i(x_-i) <= 16B.                        [2.1]

For a variable supported in any interval of length `r`, its standard deviation is at most `r/2` (Popoviciu). Therefore the actual conditional section norm is bounded by `osc_i(x_-i)/2`. Taking source expectations and summing [2.1] yields

    sum_i u_i <= 8B.                               [2.2]

No degree-two coefficient representation, balance condition or atom lower bound is hidden here. The cancellation is specifically the degree-two three-point identity.

## 3. Source matching bound and greedy ownership

For an edge `{i,j}`, let `w_ij=max_{a,b supported}|h_ij(a,b)|`. We prove

    sum_{e in T} w_e <= 4B                     [3.1]

for **every matching** `T` of pairwise disjoint edges.

Choose supported states `(a_e,b_e)` attaining `|h_e|`, and let `sigma_e` be its sign. Independently draw comparison states `a'_e~mu_i`, `b'_e~mu_j`. Double centering yields

    sigma_e h_ij(a_e,b_e)
      = E_{a'_e,b'_e} sigma_e [ f(a_e,b_e,x_rest)
          - f(a_e,b'_e,x_rest)-f(a'_e,b_e,x_rest)
          + f(a'_e,b'_e,x_rest) ],

where the rectangle is independent of the common supported `x_rest` because the function has ANOVA degree <=2.

For each disjoint matched edge, introduce a fair sign. Define `F_+` by switching the two endpoints together between the two chosen states, and `F_-` by switching the endpoints oppositely (reverse the second orientation if `sigma_e<0`). Unmatched coordinates are held at supported baseline values. Since different edges use independent fair signs, all singleton effects and all cross-matching-edge interactions have identical expectations in `F_+` and `F_-`. Only the within-edge rectangle survives:

    E(F_+ - F_- | comparison states)
      = (1/2) sum_{e in T} sigma_e rectangle_e.

Each expectation lies in `[-B,B]`, so the signed sum of rectangles is at most `4B`. Averaging the comparisons gives [3.1].

Greedily select a remaining edge with maximal `w_e`, remove all edges incident to either endpoint and repeat for positive-weight edges. The selected edges are a matching, hence total selected weight at most `4B`. Give each selected endpoint cost equal to its selected edge weight, other endpoints cost zero. Then `sum_i c_i<=8B`.

Every original edge is either selected or was removed by a selected edge of weight no smaller than itself. Assign it to an endpoint whose `c_i >= w_ij`. Zero-weight edges may be assigned arbitrarily. This establishes an **actual-coordinate** owner and the promised pair-kernel amplitude bound.

## 4. Hilbert ownership identities and conditional projection

Each owner `i` has a *set* of distinct neighbor coordinate labels `N_i`. For every neighbor `j`, the `H_i`-valued random vector `Y_ij=h_ij(·,X_j)` is mean zero and has norm at most `c_i`, by canonical double-centering and the amplitude bound. The vectors are independent as `j` ranges over the distinct neighbors (the original product law, not an artificial sample stream).

Orthogonality gives

    s_i = E||sum_{j in N_i}Y_ij||^2
        = sum_{j in N_i} E||Y_ij||^2
        = sum_{j in N_i} E_ij.

Each pair edge is assigned exactly once, so `sum_i s_i=sum_{i<j}E_ij`, and the ANOVA identities give (I) and (II).

Let

    U_i(a;X_-i) = f(a,X_-i)-E_t f(t,X_-i)
                  = h_i(a)+sum_{j != i}h_ij(a,X_j).

Conditional expectation over all coordinates not in `N_i` acts as **Hilbert projection**:

    E[ U_i(·;X_-i) | X_Ni ] = h_i + G_i.

Jensen's inequality in the original weighted Hilbert space yields

    E||h_i+G_i|| <= E||U_i|| = u_i.

Because `h_i=E U_i`, another Jensen step gives `a_i<=u_i`. The triangle inequality yields

    z_i = E||G_i|| <= u_i+a_i.

Hence `sum_i a_i<=8B` and `sum_i z_i<=16B`.

## 5. Fourth-moment transfer: the factorization inequality

Fix an owner `i` and abbreviate its independent mean-zero neighbor vectors `Y_j`. Let `v_j=E||Y_j||^2`, `s=sum_j v_j`, `S=sum_j Y_j`. The Hilbert fourth-moment expansion gives the **exact identity**

    E||S||^4 = sum_j E||Y_j||^4
      + 2 sum_{j<k}v_j v_k
      + 4 sum_{j<k}E<Y_j,Y_k>^2.

The mixed `j<k` terms satisfy `E<Y_j,Y_k>^2 <= v_j v_k` by Cauchy–Schwarz, independence and zero means. Since `||Y_j||<=c_i`, one has `E||Y_j||^4 <= c_i^2 v_j`. Thus

    E||S||^4 <= 3s^2+c_i^2 s.                 [5.1]

Log-convexity/Hölder interpolation of the L1, L2 and L4 norms gives

    s^3 <= (E||S||)^2 E||S||^4.

If `s=0`, the claim is immediate; otherwise (5.1) implies

    s <= z sqrt(3s+c_i^2) <= z(sqrt(3M)+c_i).

Since `z<=sqrt(s)<=sqrt(M)`, summing over owners yields

    sum_i s_i <= sqrt(3M) sum_i z_i + sum_i c_i z_i
              <= (16 sqrt(3)+8) B sqrt(M).

Also `sum_i a_i^2 <= sqrt(M) sum_i a_i <=8B sqrt(M)`. Therefore

    V <= (16+16 sqrt(3)) B sqrt(M)

and the final quadratic inequality follows. The argument also covers `M=0`, when all energies vanish, and the empty-index case.

## 6. What is replaced, precisely

**False Boolean-style certificate:** `sum_i sqrt(I_i(f)) <= C B`. On even-sized uniform common-alphabet products, the categorical-star family `f_n(X,Y)=s(X_Y)-(1/n)sum_i s(X_i)` has `B<2`, but `sum_{i=1}^n sqrt(I_{X_i})=sqrt(n-1)` diverges.

**Valid source-compatible certificate:** `F_SCOF=sum a_i+sum c_i+sqrt(3)sum z_i <=16(1+sqrt(3))B`, with `V<=sqrt(M) F_SCOF`. On that same categorical star, ownership can place all `Y-X_i` interactions at the `Y` coordinate; the concentration that defeats naive root influence is recorded as *one source-coordinate energy/moment bundle*.

The certificate changes the representation of interaction structure, **not** the probability space, source-coordinate influences, or the quantity being proved.

## 7. Independent audit, limitations and novelty threshold

**Proof audit A:** §§2–5 are an independent pen-and-paper reconstruction using explicit source laws, an exact switching identity, matching averaging, Hilbert independence, weighted conditional Jensen, and Hölder. No imported terminal Q2 theorem is used in the deductions.

**Finite check B:** Run `python3 verify_scof.py > check_results.json` (Python standard library only). The program reconstructs `h_i`, `h_ij`, direct resampling influences and variance from *original* source probabilities; confirms source consistency and degree 2; verifies the exact switch identity, pointwise 16B oscillation, all finite matchings' 4B bound, greedy 8B cover, exact owned energy/variance, fourth-moment polynomial inequality, and the final scalar inequality. Finite rational algebra uses `Fraction`; square roots and L1 norms use 60-digit `Decimal` with a disclosed `1e-45` numeric acceptance tolerance. All 30 test families pass (including zero-dimensional, rare-atom, heterogeneous-zero-atom, categorical star and 24 seeded random cases). These tests detect implementation defects but do **not** prove a universal assertion.

**Not proved:** historical priority; optimal coefficient; uniqueness or optimality of this factorization; degree three or higher; correlated source laws; arbitrary infinite alphabets/products; Lean kernel certification of the newly abstracted SCOF statement on different alphabet types; human-independent proof verification.

**Adversarial boundary:** If the degree bound is dropped, even fair-bit parity `f=prod_{i=1}^n X_i` has `B=1` and `u_i=1` for every `i`, so `sum u_i=n`, violating the 8B section budget for `n>8`. Independence is necessary for the owned Hilbert second-moment identity as stated. Restricting to positive support avoids unjustified manipulations of zero-weight atoms.

**Priority threshold:** A complete pre-2025 operator-space and tensor-factorization search must either derive the same factorization from earlier results with source preserving maps, or isolate and referee the first genuinely new lemma. The component techniques are classical; this paper must not claim that the combination is historically novel without that assessment.

**Next operator transition:** Formulate the factorization as a conditional-expectation-compatible tensor norm/ideal with an explicit dual certificate, and test against pre-2025 Banach-space factorization and decoupling literature. Investigate whether local changes to a small set of pair kernels permit a provably local update of the ownership costs without rebuilding a global maximal matching.

## 8. References and provenance

- Aaronson, Ambainis, Iraids, Kokainis, Smotrovs (2016), *Polynomials, Quantum Query Complexity, and Grothendieck's Inequality*, https://doi.org/10.4230/LIPIcs.CCC.2016.25 .
- Bansal, Sinha, de Wolf (2022), *Influence in Completely Bounded Block-Multilinear Forms and Classical Simulation of Quantum Algorithms*, https://doi.org/10.4230/LIPIcs.CCC.2022.28 .
- Escudero Gutiérrez (2023), *Influences of Fourier Completely Bounded Polynomials and Classical Simulation of Quantum Algorithms*, https://arxiv.org/abs/2304.06713 .
- Briët, Escudero Gutiérrez, Gribling (2024), *Grothendieck inequalities characterize converses to the polynomial method*, https://doi.org/10.22331/q-2024-11-18-1526 .
- Markov brothers inequality (classical), e.g. Pierzchała (2016), https://doi.org/10.1007/s00208-015-1294-9 ; SCOF section bound uses only elementary quadratic interpolation, not this theorem.
- Source Lean certificate: https://github.com/d3lefts/d3lefts/pull/479 and https://github.com/d3lefts/d3lefts/actions/runs/43611982294 .
- Prior failed direct Grothendieck reduction: `NIGHTFALL_Q2_2016_2024_REDUCTION_AUDIT_20261114.md` in preceding package.

**Claim ladder:** Written analytic theorem + exact finite cross-check; kernel-certified underlying scalar Q2 on finite common alphabets (separate existing receipt); SCOF abstraction / heterogeneous-type extension *not* kernel certified; independent human review pending; global novelty unverified.
