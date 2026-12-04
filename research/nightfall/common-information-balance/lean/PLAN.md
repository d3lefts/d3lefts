# Observation Capacity v0.2 — scoped Lean preparation

**State: uncompiled source candidates, terminal operational proposition defined but not proved in Lean.** Owner explicitly instructed no Lean in this turn. No workflow added or dispatched. New commits use [skip ci]; do not merge or open a PR until owner requests the compilation. Do not touch cert/generation-extraction-v6 or its existing jobs.

Source theorem: ../OBSERVATION_CAPACITY_v0.2.md. Related proof: ../DYNAMICS_OF_KNOWING_v0.1.md. Pin: docs/lean-compiler-lock.json, Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), Mathlib 9d581dfff2e41de989072ea63abf3daf69311520. Use canonical setup action and CI contract, no toolchain upgrade.

## Source dependency DAG and first-run targets

1. ObservationCapacity.lean — entropy-roof optimization and exact algebraic primitives. 13 requested declarations (generation_zero, flagged_refinement, amortized_upper, amortization_upperBound_iff, amortization_sup, sumFiber_card, intersectionFiber_card, rectangle_constant, same_sum_intersection, meter_index, meterAmp_eq, branchEntry_eq, reducedEntry_eq).
2. ObservationOperational.lean — actual normalized finite laws, Shannon/Wyner definition, posterior, positive mixture support and image determinism; actual density matrix, spectral entropy definition, pure-state entanglement and E_F infimum; exact selective Lüders map, complete local Kraus tree, resource cost infimum. 4 requested declarations (exists_positive, component_supported, product_images_constant, posterior_supported). FlagshipStatement is a definition of the target Prop, NOT a proof.
3. ObservationMeter.lean — physical local permutation/readout Kraus completeness, controlled shifts, normalized shared meter conditional on scalar normalization, actual joint amplitude and all-entry branch equality. 7 requested declarations (perm_columns, perm_complete, projector_columns, projectors_complete, meterVector_unit, shiftedReadAmp_eq, shiftedBranch_eq).

Total 24 named first-run targets. There may be elaboration errors (uncompiled). No sorry, admit or custom axiom is used in these source files. That does NOT imply correctness: explicit hypotheses and remaining unproved bridges are intentional and must not be counted as terminal theorem coverage.

## Terminal proof obligations and rejection criteria

A. Constrained generation amortization: generic roof theorem takes MixModel.concavity and actual ensemble refinement inequality. Instantiate finite Shannon entropy with mixture, prove concavity and feasibility for all priors, identify ProductEnsemble and roof. For an arbitrary classical channel, prove Bayes weights including zero outcomes, flatten finite posterior ensembles (allow near-minimizers or prove attainment), entropy chain rule. For quantum, implement arbitrary finite flagged instruments and actual spectral entropy/Holevo chain rule and data processing. Do not use assumed refinement as a final theorem. Do not identify E_F with the Holevo roof.

B. Classical exact capacity: prove product input conditional on T=(f(X_A),g(X_B)) remains product under deterministic sum. Prove any positive component of a product mixture on a fiber fixes T (prepared); obtain both entropy inequalities W(p_y)=H(T|Y=y) for independent priors. For uniform group laws prove uniformity of images and fiber using intersectionFiberEquiv and homomorphism fibers. Prove entropy <= log cardinal and uniform equality, transfer via A to all input laws. General m-block analogue needs actual direct-product summation and kernel counting, not just two-block statements. Terminal classicalCapacity f g = log2 card(intersection).

C. Quantum attainment: prove spectralEntropy well defined on density matrices (existence of nonnegative orthonormal spectrum, spectral uniqueness up to permutation, normalization); identify pureEnt and formation for rank-one state. Uniform superposition over local input groups, positive outcome gives normalized uniform fiber, image-fiber vectors orthonormal, then reducedEntry_eq identifies flat nonzero spectrum. Prove actual branch probabilities sum to one and lower bound. Include local spectator stability as a separate extension. Never count a reduced-matrix lemma as entanglement-of-formation attainment.

D. Quantum implementation: prove complete local coset projectors by quotient reps and same_sum_intersection, assemble actual Protocol tree with local coset readout, controlled shifts, local ancilla projectors, public announced sum. Use shiftedBranch_eq to show selective operator equality for *all matrix entries*, including off-diagonals, then extend to all cosets and local spectators. Choose scalar c=1/sqrt(card J) and prove hc. Convert group-indexed meter to Fin indices, tensor product local lab order, discard auxiliary registers. Show exact Implements, not just equality of outcome probabilities. A complete LOCC tree is finite round; no claims for arbitrary limiting/catalytic protocols.

E. Quantum converse: prove strong monotonicity of pure entropy of entanglement under complete local Kraus operations (concavity and unchanged remote marginal after summation); lift to E_F by ensemble refinement and infima; induct Protocol.run including classical branches, prove local ancilla discard does not increase E_F. Prove E_F(rho tensor pure meter)=E_F(rho)+pureEnt(meter) via support rigidity and spectral additivity. All pure resource implementations then have cost at least log2 card(J) by product-input witness; explicit meter achieves it. Bound amortized entanglement gain by same cost for arbitrary density inputs. No caller-supplied LOCC monotonicity or assumed optimum in terminal declaration.

F. Terminal: theorem flagship (f g : actual finite abelian homomorphisms) : FlagshipStatement f g, all obligations A-E closed; separate general Holevo-roof selective-instrument theorem with actual finite instrument data. Audit exact types and allowed axioms propext/Classical.choice/Quot.sound. Do not claim priority or independent review from green CI.

## Replay command — prepared, NOT executed

Use a future separately authorized scoped GitHub runner with canonical setup action; after the setup, copy these three files to /tmp/mathlib4. In the checked-out repository:

```bash
set -euo pipefail
SRC=research/nightfall/common-information-balance/lean
git rev-parse HEAD
sha256sum "$SRC"/*.lean
for n in ObservationCapacity ObservationOperational ObservationMeter; do
  cp "$SRC/$n.lean" "/tmp/mathlib4/$n.lean"
  (cd /tmp/mathlib4 && lake env lean -o ".lake/build/lib/lean/$n.olean" "$n.lean")
done
mkdir -p lean-receipts/observation-capacity
N=Nightfall.ObservationCapacity
O=$N.Operational
python3 scripts/lean_bridge.py "$SRC/ObservationCapacity.lean" --workspace /tmp/mathlib4 --timeout 900 --strict \
 --allow-axiom Classical.choice --allow-axiom Quot.sound --allow-axiom propext \
 --decl $N.generation_zero --decl $N.flagged_refinement --decl $N.amortized_upper \
 --decl $N.amortization_upperBound_iff --decl $N.amortization_sup \
 --decl $N.sumFiber_card --decl $N.intersectionFiber_card --decl $N.rectangle_constant \
 --decl $N.same_sum_intersection --decl $N.meter_index --decl $N.meterAmp_eq \
 --decl $N.branchEntry_eq --decl $N.reducedEntry_eq \
 --json-out lean-receipts/observation-capacity/01-core.json
python3 scripts/lean_bridge.py "$SRC/ObservationOperational.lean" --workspace /tmp/mathlib4 --timeout 900 --strict \
 --allow-axiom Classical.choice --allow-axiom Quot.sound --allow-axiom propext \
 --decl $O.exists_positive --decl $O.component_supported --decl $O.product_images_constant \
 --decl $O.posterior_supported --json-out lean-receipts/observation-capacity/02-operational.json
python3 scripts/lean_bridge.py "$SRC/ObservationMeter.lean" --workspace /tmp/mathlib4 --timeout 900 --strict \
 --allow-axiom Classical.choice --allow-axiom Quot.sound --allow-axiom propext \
 --decl $O.perm_columns --decl $O.perm_complete --decl $O.projector_columns \
 --decl $O.projectors_complete --decl $O.meterVector_unit --decl $O.shiftedReadAmp_eq \
 --decl $O.shiftedBranch_eq --json-out lean-receipts/observation-capacity/03-meter.json
python3 research/nightfall/formalization/product_space/check_receipts.py lean-receipts/observation-capacity/*.json
```

Then fresh dependency-closed kernel replay using repository's pinned leanexport/leanchecker procedure (or selected Lake package and lake check). This first-run script alone is source compile plus axiom audit, not the independent replay. Keep receipts by exact source hash. Do not launch global manuscript certification for these modules.

## Static adversarial checks

Model distinctions: all positive posterior branches only; finite generation family remains fixed or branch-indexed explicitly; real log base converted to bits; product-mixture cost is mutual information, not initial seed entropy; physical selective instrument must preserve off-diagonal entries; ancilla readout must not reveal finer basis labels; finite LOCC proof does not imply arbitrary quantum observation theorem. Product priors with degenerate support and intersection size 1 included. Nonempty finite groups; zero-probability outcomes omitted. Prior-art review remains separate from formalization.
