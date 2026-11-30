# Axiom Math: Ramanujan–Petersson formalization — ingestion v1.0

Date: 2026-11-30. Credit: Axiom Math (formalization and reported alternative comparison); Pierre Deligne (1974 theorem); upstream Mathlib, Stacks, TauCeti contributors. External prior art, not a NIGHTFALL result.

## Immutable source and scope

- Source: https://github.com/AxiomMath/RamanujanPetersson/tree/dd91d581966c5c49e9b1221afe2530e326718dba
- Commit dd91d581966c5c49e9b1221afe2530e326718dba, dated 2026-11-29; report blob 42a8a92e2f68925621329043367ad88d339cf957.
- README, challenge, comparator configuration, solution entry, both theorem endpoints, Gamma0 assembly and power-sum lemmas inspected at that commit. Recursive file inventory retrieved. Report PDF link located but raw PDF retrieval failed; no claim of full report review or dependency-wide proof audit.
- Claim: for N>=1, integer k>=2, normalized holomorphic cusp eigenforms, |a_p| <= 2 p^((k-1)/2) for p prime not dividing N, both Gamma0(N) and Gamma1(N) with any nebentypus. The challenge structure named HolomorphicNewform does not impose primitivity. Not the general Maass/automorphic conjecture. Established theorem; reported alternative proof route, novelty not independently established.

## Proof architecture and mathematical operator

Gamma0 assembly matches modular and geometric traces, using a common elliptic-curve sum. After canceling a common large main term, the Hecke recurrence trace and extra positive spectral multiplicities are expressed as a bounded-radius power sum plus error O((n+1)^d r^n), where r=p^((k-1)/2). The recurrence multiset contains roots alpha,beta with alpha+beta=a_p and alpha*beta=p^(k-1). Bound each root by r, then triangle inequality. The level is raised by 5 or 7 distinct from p; nonzero Gamma0 forms force even weight. The nebentypus endpoint uses its separate all-level branch. The geometric and modular inputs are not independently audited here.

Key reusable source files (relative to immutable source):
- RamanujanPetersson/Analysis/PowerSumAux.lean: false_of_unimodular_powerSum, norm_geom_le, sum_pow_mul_geom.
- RamanujanPetersson/Analysis/PowerSumBound.lean: norm_le_of_powerSum_eq_of_nonneg.
- RamanujanPetersson/Gamma0/Analysis/PowerSumPoly.lean: norm_le_of_powerSum_poly.
- RamanujanPetersson/Gamma0/Assembly/Main.lean: norm_coeff_le_of_five_le.
- RamanujanPetersson/Gamma0/LinearAlgebra/HeckeSeqTrace.lean (assembly dependency; not separately audited).

Operator: positive-multiplicity spectral isolation by phase-matched geometric averaging. For a nonempty finite multiset L of complex numbers, S_n=sum(z^n), s=max |z|, one has limsup |S_n|^(1/n)=s. If s=0 this is immediate. Otherwise normalize by s and rotate by the inverse phase of a chosen maximal-modulus root z0. The Cesaro mean of the resulting sequence converges to the positive integer multiplicity of z0: each other equal-modulus phase has a bounded geometric sum, and each smaller-modulus term has bounded partial sums. Therefore a uniform bound |S_n| <= K(n+1)^d r^n with r<s would force the normalized average to zero, contradiction. Upper bound follows from |S_n| <= |L| s^n. This is an elementary reformulation of the source mechanism, not a novelty claim. The polynomial-error lemma follows by the triangle inequality on the bounded-radius comparison multiset M.

## Transfer hypotheses (not new research claims)

1. Spectral observability / Paper V / tensor research: if a finite operator has a trace-power identity with positive algebraic multiplicities and a radius-controlled comparator plus subexponential error, isolate its spectral radius without diagonalizability (trace of A^n equals sum of eigenvalues to the nth power, with algebraic multiplicity). Do not infer singular-value or operator-norm control for nonnormal matrices. For PSD operators, the operator norm equals spectral radius; a trace-power bound then suffices.
2. Finite horizon: for W a nonempty unit-circle multiset and w0 in W with multiplicity m, B=sum_{w != w0} 2/|1-w/w0| (count multiplicities). For any N>=1,
   m N <= B + sum_{n=1}^N |sum_{w in W} w^n|.
   Proof: rotate each power by w0^(-n), sum over n, separate equal phases, bound each remaining geometric sum by its contribution to B. If observed sums obey K(n+1)^d q^n with 0<=q<1 through N, the RHS is at most B+K sum_{n=1}^N (n+1)^d q^n. This gives a finite contradiction test if the phase-separation budget B is certified. A smaller-radius tail can be bounded by its own geometric sum. This is a direct finite inequality implicit in upstream proof, not an independently novel theorem.
3. Failure modes: signed weights at identical roots can cancel exactly; finite power sums alone can hide a root (M equally spaced roots of radius s give S_n=0 for 1<=n<M); close phases make B large; a nilpotent nonnormal matrix can have zero traces of all positive powers but arbitrarily large norm. No claim that these operators solve the cubic influence problem or yield a new query bound.

Cheapest decisive follow-up: recover the actual tensor/spectral-observability trace family and check whether its moments are full traces or weighted/signed observations; if full/positive and a uniform bound exists, compare against the current radius estimate. Independent audit: check exact root-of-unity examples, duplicate roots and nonnormal nilpotent matrices, and verify the proposed trace identity before claiming any improvement. Stop if positivity or the requisite all-order/finite-gap bound fails. No new numerical gain or novelty gate claimed.

## Formal verification architecture

- Challenge/Basic.lean states both exact public theorems using Mathlib only; its intentional sorry placeholders are NOT solution proofs.
- Solution/Basic.lean imports Gamma0.Statement and Nebentypus.Statement, whose theorem bodies were inspected.
- Comparator/comparator.json lists RamanujanPeterssonGeneral.ramanujan_petersson and RamanujanPeterssonNebentypus.ramanujan_petersson; permitted axioms propext, Quot.sound, Classical.choice; enable_nanoda=false.
- Replay command from upstream: lake env comparator Comparator/comparator.json (Linux, comparator installed separately).
- Lean v4.35.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b; TauCeti vendored. Apache-2.0 license at root and TauCeti license noted. No bulk source vendoring or dependency changes in NIGHTFALL.
- Public Lean run at pinned head was cancelled: https://github.com/AxiomMath/RamanujanPetersson/actions/runs/46298348895. Previous commit run failed: https://github.com/AxiomMath/RamanujanPetersson/actions/runs/43121297353. These do not refute the proof and do not provide a successful receipt. Upstream reports formalization; independent replay NOT performed. Neither run is treated as a proof receipt.
- Transfer recommendation: use a Mathlib-only statement boundary and an exact comparator theorem-name/axiom allowlist as an optional interoperability pattern for new formalization where appropriate. Do not replace existing NIGHTFALL E2E workflow, reopen already certified papers, import old passport/warrant machinery, or initiate local Lean builds.

Secondary corroboration (not proof): https://aiproofwatch.com/updates/axiom-s-alternative-proof-of-the-ramanujan-petersson-bound-868c2432 describes the open modular curve comparison and acknowledges the cancelled public build. Report: https://github.com/AxiomMath/RamanujanPetersson/blob/dd91d581966c5c49e9b1221afe2530e326718dba/TechnicalReport.pdf

Status: external source ingestion; selected source inspected; upstream verification reported, no independent kernel replay; transfer hypotheses only. Discovery graph edge: positive spectral multiplicity -> phase-matched averaging -> radius isolation -> exact trace representation audit -> candidate transfer to tensor and spectral-observability programs; finite-gap and nonnormal limitations preserved.
