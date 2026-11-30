# Tensor Character v2.1 — single-environment Lean certification: handoff

Manuscript: `NIGHTFALL_Tensor_Character_v2.1.pdf`, SHA-256
`e1b2093e46add80431cc022ba7f89568da1098e4f01840084b8cfaf2c9c23310`.
Branch: `nightfall/tc21-dev`. Project: `research/nightfall/tensor-character-v21-e2e/project`
(plain Lean modules, pinned Lean v4.36.0-rc2 / Mathlib `9d581dff…`, no Lake project).

## Why this exists

The earlier attempt split the manuscript into ~20 isolated Lake projects with copied,
diverging definition files (three different `Models.lean`, two `Selector.lean`,
separate `Primitive`s). Lemmas proven in one unit could not be used in another, and
the closure gate counted declaration *names*. The headline theorems (Theorem 1's norm
bound, Theorem 2, Cor 3, Thm 12, Cor 13, small-fiber bound) never had Lean source.
Here every result is proven in **one** environment, from the actual model.

## Dev loop (diagnostics, not certification)

Push to `nightfall/tc21-dev` → workflow `nightfall-tc21-dev.yml` compiles every module
in dependency order on the pinned runner, continues past failures, prints every
diagnostic, caches `.olean`s by source hash. Unchanged modules are skipped (a full
cold build is ~6 min; `SymbolPartition` alone ~5 min). **Wait for the result before the
next push.** Read logs via `GET /repos/d3lefts/d3lefts/actions/jobs/{id}/logs`.

## Status (modules compile, no `sorry`)

| Manuscript item | Lean | File |
|---|---|---|
| Lemma 4 (connected locality) | `connected_vset` (bridges certified `rank_connected_locality`) | TensorCover |
| Lemma 5 (block sum) | `actual_cube_block_bound`, `cluster_partition_bound` | BlockSolution, Cluster |
| Lemma 6 (direct-sum factorization) | `reduce_direct_sum` | Direct |
| §5.2 Eq. (5)–(6), Lemma 7 | `symbol_log_partition`, `symbol_log_disconnected_zero`, `symbol_log_small_zero`, `symbol_log_norm_bound`, `ellC_vanish` | SymbolPartition, SymbolLog, LogNorm, TensorCover |
| §5.3 Eq. (7) | `canonical_eval`, `canonical_expansion` (pointwise on the full cube) | Expansion |
| §6 Eq. (8) | `cluster_cover_bound`, `tensor_cover_bound` | Cluster, TensorCover |
| §6 color separation, Eq. (9), Remark 8 core | `prodOp_expand`, `prodOp_bound`, `tuple_block_bound`, `abstract_norm_bound` | NormBound |
| Theorem 1 | `direct_primitive_extension`, `tensor_norm_bound`, `Wt_small`, `Wt_poly` | Theorem1 (compiling) |
| Lemma 9 (general K_d) | `primitive_fiber_bound` | ActualFiber |
| Lemma 10 | `root_influence_sum` | RootInfluence |
| Theorem 2 (general K_d) | `simulation_of_fiber`, `nonadaptive_simulation_general`, `degree_zero_simulation` | Theorem2 (compiling) |
| Cor 11 ingredients | `polynomial_loss_transfer` | LossTransfer |
| Cor 3 ingredients | `quantum_acceptance_degree` (pure state, contraction gates, effect 0≤E≤I) | QuantumDegree |

## Kernel-certified so far

Run 46508224368 (`kernel-replay` job, `nightfall_source_replay.py`, leanchecker + named axiom
audit, only propext/Classical.choice/Quot.sound): `direct_primitive_extension` (Theorem 1 in
full), `tensor_norm_bound`, `abstract_norm_bound`, `canonical_expansion`, `Wt_small`, `Wt_poly`,
`simulation_of_fiber`, `nonadaptive_simulation_general` (Theorem 2 with K_d),
`degree_zero_simulation`.

## Existing sources to reuse for the rest (do not re-prove)

- Theorem 12 core: commits 577337430a, 533feded8a, 8b1f774b12 →
  `research/nightfall/tensor-character-v12-robust-{geometry,product,list}/project/*.lean`
  (heavy/light incidence, isolated product mode mass, code list cardinality, component count);
  entropy/general-auxiliary Wyner: `research/nightfall/formalization/product_space/SynthesisWynerEntropy.lean`
  (`wynerGen`, `wyner_general_lower_of_component_entropy`) + `Route1WynerGeneral.lean`.
- Corollary 13: `research/nightfall/formalization/structural_information/PaperVITensorTerminal.lean`
  (`code_exact_parameters`) and `SynthesisTensorDistance.lean` (`exact_distance`).
- K_d^small exceptional case: commit a6c8b7dc90 →
  `research/nightfall/tensor-character-v12-tail-rigidity/project/Solution.lean` (`full_rank_tail_rigidity`).
- Corollary 3: `QuantumDegree.quantum_acceptance_degree` (already in this project). Plan: finite
  ensemble `acceptance = ∑ w_k Re⟨run ψ_k, E run ψ_k⟩`; c := ∑ w_k • g_k (degree 2T, values in
  [0,1]); apply `nonadaptive_simulation_general` with d = 2T; clip F (|clip F − a| ≤ |F − a| from
  `clip_loss_le` + `sq_le_sq`).
- Exponents: `Kbound ≤ (1 + (2d−1)·∑_u C(dQ^{2d−2},u))·L^{2d−2}` (Q ≥ 1), times `Wt_poly`
  (d ≥ 3) or `Wt_small` (d ≤ 2) → `C·L^{2d−2+2(d−2)}`; d = 2T gives 8T − 6.

## Remaining obligations (in order)

1. **Theorem 2 exponents.** `∃ C, ∀ L ≥ 1, Kbound L Q d · (2d²3^{d-1}W_d)² ≤ C L^{2d-2+2(d-2)}`
   via `Kbound ≤ (2d-1)L^{2d-2}·∑_u C(dQ^{2d-2},u)` and `Wt_poly`.
2. **Corollary 3.** Wrap `quantum_acceptance_degree` with d = 2T into `simulation_of_fiber`;
   mixed states as finite ensembles `∑ p_k |ψ_k⟩⟨ψ_k|` (convex combination keeps degree
   ≤ 2T and range [0,1]); clipping to [0,1] via `clip_loss_le`; T = 0 constant.
3. **Corollary 11.** Needs a risk version of Theorem 2: re-prove (private in SimulationCore)
   `transcript_eval` and the Parseval risk bound `E_s (P - G_J)² ≤ r`; prove
   `|G_J| ≤ W_d` (G_J = cube conditional expectation onto J) and `deg G_J ≤ d`;
   full-read fallback; then `polynomial_loss_transfer` with μ = law of x(s).
4. **Lemma 9 small-degree refinement** `K_d^small` (52 = Bell(5), exceptional rank-4
   matrix case, flattening argument). No prior source. Then Theorem 2 with
   `K̃_d = min(K_d, K_d^small)` for d ≤ 4 and exponents 0,1,4,7.
5. **Theorem 12.** Wyner common information with general auxiliaries:
   formalize `I(W;Z) = ∫ KL(κ(w) ‖ P_Z)` for finite Z, data processing per w,
   list-size entropy bound with h₂ ≤ 1, isolated-set product-measure lemma
   (sorted-marginal mixture of uniform initial segments), heavy/light split.
   K-component product mixture bound.
6. **Corollary 13.** [3,2,2]^{⊗L}: length 3^L, dimension 2^L, distance 2^L (slice
   induction), then Theorem 12 with t ≤ αD and the polynomial-vs-2^L comparison.
7. **Main.lean + certification.** One module importing everything, a `#print axioms`
   line for every endpoint; run `scripts/nightfall_source_replay.py` with
   `modules: ["Main"]` (compiles, `leanchecker`, named axiom audit); update
   `.nightfall/coverage/tensor-character-v21.json` to point every obligation at these
   single-environment declarations.

## Pinned-environment gotchas learned

- `Finset.prod_le_prod` here has no nonnegativity args; use `Finset.prod_le_prod₀`.
- `if tupleDisjoint V` needs `attribute [local instance 10] Classical.propDecidable`
  (low priority so ordinary decidability instances still win).
- `rw` fails on beta-redexes left by `sum_congr`/`sel_sum`; insert `dsimp only` or
  `beta_reduce`, or pass the lambda explicitly.
- `Selector.flip` collides with `Function.flip`; use the `flip1` abbrev in Cluster.
- `Fintype.sum_unique` on `Fin 0 → X` yields `default`; finish with `split_ifs`, not
  `rw [if_pos …]` (instance mismatch on `default`).
- Prefer `LinearOrder I` over a separate `DecidableEq I` everywhere in this project.
