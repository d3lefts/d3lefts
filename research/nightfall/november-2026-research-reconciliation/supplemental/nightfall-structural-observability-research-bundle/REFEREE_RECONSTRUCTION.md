# Independent-proof reconstruction target and adversarial audit

**Research note:** Structural Observability After a Small Separator (NIGHTFALL, 13 Nov 2026). This is an *author-side* second reconstruction and audit plan, not a human non-author referee report.

## Dependency graph

1. Finite-product Q2 premise: bounded Hoeffding degree <=2 on an independent product implies `Var(f)^2 <= C2 B^2 max I_block`; C2=(10+2sqrt2)^2(1+sqrt3)^2. Source: `Q2_SOFT_OWNERSHIP_SOURCE_NOISE_BRIDGE_20261113.md`, GitHub.
2. Algebraic site degree <=2, under arbitrary pinning and grouping into disjoint blocks, implies block Hoeffding degree <=2. Proof: every original site-pair term touches <=2 blocks; product conditional expectation cannot increase maximal block support.
3. Exact block-potential descent: for any remaining independent-block law, the conditional energy of every block other than the one read is a conditional expectation that survives averaging over the newly read block. The disappearing selected term is exactly its block conditional-resampling influence. No exchange of maximum with expectation is used.
4. Reciprocal-drift upper: `P <=2 Var`, Q2 gives `max I_b >= P^2/(4 C2 B^2)`; hence `E P_t <=4 C2 B^2/t` by Jensen and reciprocal telescoping. This counts whole-block reads, not a single-coordinate influence policy.
5. Local-gap site bound: condition on all other blocks, apply *the same block's actual-law* Poincare inequality, then integrate. Do not replace original dependent single-site conditional laws by artificial product refresh laws.
6. Pair Ising gap: expand `g=a+bx+cy+dxy`. Under `nu_t=(1+txy)/4`, `Var(g)=b^2+c^2+2tbc+(1-t^2)d^2`, `sum I_site(g)=(1-t^2)(b^2+c^2+2d^2)`. Sharp spectral gap is `1-|t|`.
7. Star lower: even given the hub for free, each leaf pair untouched by any transcript retains exact conditional variance `1-t^4`. At least `m-r` untouched pairs survive after `r` distinct leaf reads, so `risk >= (1-t^4)(m-E r)/m^2`, requiring `E r>=m/2` to achieve half the initial residual variance. It applies to arbitrary randomized adaptive policies with the SAME read interface.
8. Posterior-value observer: posterior models are sampled fresh independently for **each evaluation call**, and shared synthetic state pairs are used for the two cross-product factors. Four distinct model draws are needed per influence estimate under the listed contract. State observation, synthetic sampling, model evaluation, inference arithmetic, and certificate checking are charged separately.

## Counterexample / scope attacks

- **Independence of proper marginals is insufficient.** Parity-biased full-support distributions have uniform independent proper marginals yet influence of `f=x_1` can approach zero while `Var(f)=1`.
- **Strong local coupling necessitates the inverse spectral gap** for *single-site conditional resampling influence*, even with only 2 coordinates; the dimer ratio `(1+t)/(1-t)` diverges as `t->1`.
- **Influence is not one-step prediction gain.** In the same dimer, gain from reading `x` is `(1+t)^2/4`, while full-conditional influence is `(1-t^2)/4`. Their ratio diverges. This is why the separator theorem observes full independent blocks rather than pretending heat-bath influence is the immediate value-of-information.
- **Structure is given, not discovered for free.** Finding a smallest separator can itself be computationally hard; the theorem is conditional on a supplied and verified partition.
- **Global dependence penalty has moved into neither the oracles nor a hidden normalizer.** Given explicit positive local factors, after observing separator value `z`, only the component-local partition functions need normalization. This requires `a^k` work per component, not `a^s` or `a^n`; verifying the factor source is a separate trust assumption.
- **Novelty.** Cutset conditioning is classical (Mateescu--Dechter, IJCAI 2005). The 2024 mixing-measures influence theorem is much broader in a different direction. This note's transfer is a Q2-based application, not a worldwide-priority claim.

## Independent finite checker design (precommitted to falsifiers)

- Checker 1: exact Fraction enumeration on 34 random finite two/three-dimer laws, validates local-gap comparison, global/block Q2 corollaries, actual history-dependent potential descent, and the sharp dimer formula. 869 assertions.
- Checker 2: separate probability implementation for correlated star laws with 1,2,3 leaf pairs and 3 rational couplings; enumerates all possible revealed leaf subsets and values conditioned on the hub, validates untouched-pair variance lower bound, conditional pair factorization and leaf correlations. 17,415 assertions.
- Checker 3: exact connected high-temperature Ising paths/cycles (4,5,6 vertices) with couplings +/-1/4,1/8 and 18 random quadratic observables per source, with exact Dobrushin row norms. 1,314 assertions. **This is only a non-decisive search**; no theorem for connected high-temperature graphs follows.

## Next falsifiable mathematical test

Build weakly coupled blocks connected through at most one edge per block, bound the error in the block-energy identity under a one-edge source perturbation, and try to prove the product-Q2 transfer with a polynomial coupling-margin penalty. Challenge that bound using alternating-sign Ising cycles and a parity-like higher-order conditional dependency. Do not extrapolate from the finite audits.
