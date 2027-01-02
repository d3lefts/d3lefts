# NIGHTFALL v21 — Dedekind arithmetic divergence bridge
2027-01-02 UTC. Companion to the 81-endpoint v21 native analytic kernel checkpoint (commit b3d5ada7cfa8cdc0f2b7dc8a06f81c246b0a65df).

This package proves the analytic-arithmetic deduction to a sufficiently large finite prime menu once the exact orbit-field Euler product is identified. It eliminates Chebotarev distribution from that deduction entirely, rather than using the previous fourth-moment or density assumptions. The theorem is proved with explicit input data; this is not end-to-end certification of the ordinary number-field local-zero theorem yet.

1. For genuine finite G-sets X,Y, the integer orbit coefficient of X×X + Y×Y − 2X×Y times |G| equals the sum of their squared integer character differences, and is strictly positive when the characters differ. Uses actual Mathlib Burnside lemma and fixed-point product equivalences.
2. For genuine Mathlib number fields, the class-number residue formula supplies the actual log singularity: log |ζ_K(s)| + log(s−1) tends to log of the class-number residue as real s↓1. A finite family with a positive signed total pole coefficient has log sum tending to +∞. No arbitrary-zeta or pole axiom is introduced.
3. Exact prime-square to weighted first-absolute-moment comparison, and extraction of a finite menu of arbitrarily large total weight from this divergence.
4. Uniform absolute bound for every higher Euler power using exact geometric and telescoping majorants over all integers p≥2. No auxiliary bounded-tail premise is needed for these terms.
5. Joined theorem Nightfall.V21.Dedekind.finite_menu_from_actual_frobenius uses literal permutation characters at a supplied Frobenius map and good-prime mask, Mathlib Dedekind zetas, exact finite G-set Burnside pole coefficient, and the log Euler expansion. It deduces the precise log(p)/(p+1) weighted |difference| prime-menu threshold. The remaining arithmetic inputs are the actual orbit fields and log Euler-factor identification including bounded finitely many ramified factors (and the initial inequality of permutation characters). No Chebotarev or general Rankin–Selberg hypothesis appears.

## Open gates
- Show equality of characters implies equality of every local factor of two number fields, including ramified primes via Frobenius on inertia invariants, so actual unequal Dedekind zetas give distinct characters.
- Supply actual fixed fields of stabilizers for the three finite products and their standard log Euler factors. This is the remaining classical arithmetic bridge for the number-field pair. The completed-zeta explicit formula and concrete compact/Riesz filter construction in the preceding checkpoint remain required for the eventual local asymmetric-zero theorem.
- Do not overgeneralize this shortcut to arbitrary Artin or cuspidal automorphic families.

## External source inspection (not replayed)
The external repository latticedefect/unified-field-lean was checked at HEAD 682fce3d91954471fd53fe5ed27e881efff7a4ec, whose Lean pin is 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:
- Vendor/Whole/Dec26/NFExplicit/ZeroDensity.lean, theorem zero_density, actual arbitrary-Dedekind continuation local multiplicity bound by Jensen. Its mathematical proof body uses growth/lower estimates, not critical-line placement. Imports include DedekindFEWeil, whose source includes a ported ERH result; a dependency cone and kernel replay are needed to establish exact independence.
- Vendor/Whole/Dec25/InputJoins/DedekindFE.lean: actual completed functional equation bridge using Alpöge.
- Vendor/Whole/Dec25/InputJoins/DedekindFEWeil.lean: exact right-line log derivative factor split and explicit_formula_field for real autocorrelation windows, not the translated v21 test. The particular ZeroData.strip calls xiK_zero_re (ported ERH), so not a drop-in for the no-GRH-method proof. Port the right-line split and linear driver with the ordinary strip property, or explicitly report inherited ERH dependencies. No external code copied into this archive.
- Alpöge port M64436 supplies log zeta as exponential of a Dirichlet series in that external work. Investigate its exact local Euler-coefficient statement on a compatible pin rather than assuming the power coefficient expression above matches it.

## Replay
Same Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The six modules and exhaustive audit are separate from the prior 81 endpoints. Use REPLAY.sh with built pinned Mathlib. No external repository modified.


## Verification receipt
```json
{
  "source_module_builds": 6,
  "independent_module_replays": 7,
  "new_endpoints": 20,
  "axiom_audits": 20,
  "nonstandard_axioms": 0,
  "cumulative_v21_endpoints": 101,
  "classical_end_to_end": false,
  "toolchain": [
    "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)",
    "d13f23b723b8a846827a245b89c10fc7d3f11612"
  ]
}
```


## Full axiom audit
```text
'Nightfall.V21.Dedekind.fixedCount_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.fixedCount_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.squared_character_orbit_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.poleMultiplicity_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_dedekind_log_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_family_log_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.actual_family_log_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.square_signal_le_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.nonSummable_prime_signal_of_actual_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Nightfall.V21.Dedekind.finite_prime_signal_of_actual_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.reciprocal_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.reciprocal_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.reciprocal_majorant_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.geometric_local_majorant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.bounded_euler_higher_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.signed_euler_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.finite_menu_from_orbit_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.fixedCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.charDifference_abs_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nightfall.V21.Dedekind.finite_menu_from_actual_frobenius' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## BurnsideBridge.lean
```lean
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace Nightfall.V21.Dedekind

variable {G X Y : Type*} [Group G] [Fintype G]
  [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]

/-- Ordinary permutation character of a finite G-set. -/
noncomputable def fixedCount (X : Type*) [MulAction G X] [Finite X] (g : G) : ℕ :=
  Nat.card (MulAction.fixedBy X g)

/-- The orbit count is the integer pole coefficient in the permutation
    representation argument; this is not inferred from numerical Frobenius data. -/
noncomputable def orbitCount (G X : Type*) [Group G] [MulAction G X] [Finite X] : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G X)

noncomputable def fixedProdEquiv (g : G) :
    MulAction.fixedBy (X × Y) g ≃ (MulAction.fixedBy X g × MulAction.fixedBy Y g) where
  toFun p := ⟨⟨p.1.1, MulAction.mem_fixedBy.mpr
    (congrArg Prod.fst (MulAction.mem_fixedBy.mp p.2))⟩,
    ⟨p.1.2, MulAction.mem_fixedBy.mpr
    (congrArg Prod.snd (MulAction.mem_fixedBy.mp p.2))⟩⟩
  invFun p := ⟨(p.1.1,p.2.1), MulAction.mem_fixedBy.mpr
    (Prod.ext (MulAction.mem_fixedBy.mp p.1.2) (MulAction.mem_fixedBy.mp p.2.2))⟩
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

theorem fixedCount_prod (g : G) :
    fixedCount (X×Y) g = fixedCount X g * fixedCount Y g := by
  unfold fixedCount
  rw [Nat.card_congr (fixedProdEquiv (X := X) (Y := Y) g), Nat.card_prod]

theorem fixedCount_sum (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Finite X] :
    ∑ g : G, fixedCount X g = orbitCount G X * Fintype.card G := by
  classical
  letI : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun g => Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  unfold fixedCount orbitCount
  simp only [Nat.card_eq_fintype_card]
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

/-- Signed orbit pole coefficient of X×X + Y×Y − 2X×Y. -/
noncomputable def poleMultiplicity (G X Y : Type*) [Group G] [MulAction G X]
    [MulAction G Y] [Finite X] [Finite Y] : ℤ :=
  orbitCount G (X×X) + (orbitCount G (Y×Y):ℤ) - 2*(orbitCount G (X×Y):ℤ)

/-- Burnside's lemma identifies the precise pole multiplicity with the
    squared permutation-character norm. -/
theorem squared_character_orbit_identity :
    (∑ g : G, ((fixedCount X g:ℤ)-(fixedCount Y g:ℤ))^2) =
      poleMultiplicity G X Y * (Fintype.card G:ℤ) := by
  classical
  have h1 := congrArg (fun n : ℕ => (n:ℤ)) (fixedCount_sum G (X×X))
  have h2 := congrArg (fun n : ℕ => (n:ℤ)) (fixedCount_sum G (Y×Y))
  have h3 := congrArg (fun n : ℕ => (n:ℤ)) (fixedCount_sum G (X×Y))
  push_cast at h1 h2 h3
  calc
    _ = (∑ g : G, ((fixedCount (X×X) g:ℤ) + (fixedCount (Y×Y) g:ℤ) -
      2*(fixedCount (X×Y) g:ℤ))) := by
      apply Finset.sum_congr rfl
      intro g _
      simp only [fixedCount_prod]
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        h1, h2, h3, poleMultiplicity]
      ring

/-- Distinct characters imply a strictly positive INTEGER pole multiplicity,
    without needing any distribution theorem for Frobenius classes. -/
theorem poleMultiplicity_pos (hd : ∃ g : G, fixedCount X g ≠ fixedCount Y g) :
    0 < poleMultiplicity G X Y := by
  obtain ⟨g,hg⟩ := hd
  have hneq : (fixedCount X g:ℤ)-(fixedCount Y g:ℤ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hg)
  have hsum : 0 < ∑ a : G, ((fixedCount X a:ℤ)-(fixedCount Y a:ℤ))^2 := by
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨g,mem_univ _,sq_pos_of_ne_zero hneq⟩
  rw [squared_character_orbit_identity] at hsum
  have hc : 0 ≤ (Fintype.card G:ℤ) := by positivity
  exact pos_of_mul_pos_left hsum hc

#print axioms fixedCount_prod
#print axioms fixedCount_sum
#print axioms squared_character_orbit_identity
#print axioms poleMultiplicity_pos
end Nightfall.V21.Dedekind
```


## PoleLog.lean
```lean
import BurnsideBridge
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter Set Finset NumberField
open scoped Topology BigOperators
namespace Nightfall.V21.Dedekind

/-- This uses Mathlib's actual Dedekind zeta Dirichlet series and its
    unconditional class number formula, not a postulated simple pole. -/
theorem actual_dedekind_log_balance (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => Real.log ‖dedekindZeta K (s:ℂ)‖ + Real.log (s-1))
      (𝓝[>] (1:ℝ)) (𝓝 (Real.log (dedekindZeta_residue K))) := by
  have hn : Tendsto (fun s : ℝ => ‖((s-1:ℝ):ℂ) * dedekindZeta K (s:ℂ)‖)
      (𝓝[>] (1:ℝ)) (𝓝 (dedekindZeta_residue K)) := by
    have ht := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
    simpa [Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (dedekindZeta_residue_pos K).le] using ht
  have hlog := (Real.continuousAt_log (dedekindZeta_residue_ne_zero K)).tendsto.comp hn
  apply hlog.congr'
  have hp : ∀ᶠ s in 𝓝[>] (1:ℝ), 0 < ‖((s-1:ℝ):ℂ)*dedekindZeta K (s:ℂ)‖ :=
    (tendsto_order.1 hn).1 0 (dedekindZeta_residue_pos K)
  filter_upwards [self_mem_nhdsWithin, hp] with s hs hspos
  change 1 < s at hs
  change Real.log ‖((s-1:ℝ):ℂ)*dedekindZeta K (s:ℂ)‖ =
    Real.log ‖dedekindZeta K (s:ℂ)‖ + Real.log (s-1)
  have hs' : 0 < s-1 := sub_pos.mpr hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.le] at hspos ⊢
  have hζ : ‖dedekindZeta K (s:ℂ)‖ ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hspos
    exact (lt_irrefl 0) hspos
  rw [Real.log_mul hs'.ne' hζ, add_comm]

/-- A finite signed sum of TRUE Dedekind zetas has a log singularity
    with coefficient exactly the sum of the signed integer multiplicities. -/
theorem actual_family_log_balance {ι : Type*} [Fintype ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) :
    Tendsto (fun s : ℝ => (∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖)
      + (∑ i,(a i:ℝ))*Real.log (s-1))
      (𝓝[>] (1:ℝ)) (𝓝 (∑ i, (a i:ℝ)*Real.log (dedekindZeta_residue (K i)))) := by
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (actual_dedekind_log_balance (K i)).const_mul (a i:ℝ))
  apply h.congr'
  filter_upwards [] with s
  simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

/-- The same true family diverges whenever the signed pole coefficient
    is strictly positive. -/
theorem actual_family_log_divergence {ι : Type*} [Fintype ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (ha : 0 < ∑ i,(a i:ℝ)) :
    Tendsto (fun s : ℝ => ∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖)
      (𝓝[>] (1:ℝ)) atTop := by
  have hl : Tendsto (fun s : ℝ => s-1) (𝓝[>] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_inf.mpr
    constructor
    · have ht : Tendsto (fun s : ℝ => s-1) (𝓝 (1:ℝ)) (𝓝 (1-1)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using ht.mono_left nhdsWithin_le_nhds
    · rw [tendsto_principal]
      refine mem_of_superset self_mem_nhdsWithin (fun x hx => ?_)
      change 0 < x-1
      exact sub_pos.mpr hx
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hl
  have hc := hlog.const_mul_atBot ha
  have hbalance := actual_family_log_balance K a
  let L := ∑ i, (a i:ℝ)*Real.log (dedekindZeta_residue (K i))
  apply tendsto_atTop.2
  intro b
  have hlow := (tendsto_order.1 hbalance).1 (L-1) (by change L-1<L; linarith)
  have hu := (tendsto_atBot.1 hc) (L-1-b)
  filter_upwards [hlow, hu] with s hs ht
  change L-1 < (∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) +
    (∑ i,(a i:ℝ))*Real.log (s-1) at hs
  change (∑ i,(a i:ℝ))*Real.log (s-1) ≤ L-1-b at ht
  linarith

#print axioms actual_dedekind_log_balance
#print axioms actual_family_log_balance
#print axioms actual_family_log_divergence
end Nightfall.V21.Dedekind
```


## PrimeDivergence.lean
```lean
import PoleLog
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Set Finset NumberField
open scoped BigOperators Topology
namespace Nightfall.V21.Dedekind

/-- Exact comparison needed to turn the divergent square-character signal
    into the prime coefficient weight in v21, with no Chebotarev premise. -/
theorem square_signal_le_weight (p d D : ℝ) (hp : 2 ≤ p) (hd : |d| ≤ D) :
    d^2/p ≤ (2*D/Real.log 2) * (|d| *Real.log p/(p+1)) := by
  have hp' : 0 < p := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := (abs_nonneg d).trans hd
  have hlog : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp
  have hweight : Real.log 2/(2*p) ≤ Real.log p/(p+1) :=
    div_le_div₀ (hl.le.trans hlog) hlog (by linarith) (by linarith)
  calc
    d^2/p = |d|^2/p := by rw [sq_abs]
    _ ≤ D* |d|/p := by
      apply div_le_div_of_nonneg_right _ hp'.le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg d)
    _ = (2*D/Real.log 2) * (|d| *(Real.log 2/(2*p))) := by
      field_simp
    _ ≤ (2*D/Real.log 2) * (|d| *(Real.log p/(p+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight (abs_nonneg d))
        (by positivity)
    _ = _ := by ring

/-- Analytic deduction from actual log-pole divergence. The sole input here
    not discharged by Mathlib is the arithmetic identification of the
    signed orbit Euler factors with this prime-square log expansion plus
    a uniformly bounded error. -/
theorem nonSummable_prime_signal_of_actual_log {ι κ : Type*} [Fintype ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (ha : 0 < ∑ i,(a i:ℝ))
    (p d : κ → ℝ) (D E : ℝ) (hD : 0 ≤ D)
    (hp : ∀ j, 2 ≤ p j) (hd : ∀ j, |d j| ≤ D)
    (hexp : ∀ s : ℝ, 1 < s →
      |(∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
        (∑' j, (d j)^2/(p j)^s)| ≤ E) :
    ¬ Summable (fun j => |d j| *Real.log (p j)/(p j+1)) := by
  intro hsum
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : Summable (fun j => (d j)^2/(p j)) :=
    Summable.of_nonneg_of_le (fun j => by positivity [hp j])
      (fun j => square_signal_le_weight (p j) (d j) D (hp j) (hd j))
      (hsum.mul_left _)
  let M := ∑' j, (d j)^2/(p j)
  have hbounded (s : ℝ) (hs : 1 < s) :
      (∑' j, (d j)^2/(p j)^s) ≤ M := by
    have hle (j : κ) : (d j)^2/(p j)^s ≤ (d j)^2/(p j) := by
      have hh := hp j
      have hre : p j ≤ (p j)^s := by
        calc
          p j = (p j)^(1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hre
    have hsum' := Summable.of_nonneg_of_le (fun j => by positivity [hp j]) hle hbound
    exact hsum'.tsum_le_tsum hle hbound
  have hdiv := actual_family_log_divergence K a ha
  have hev := (tendsto_atTop.1 hdiv) (M+E+1)
  have he : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hbig⟩ := (he.and hev).exists
  change 1 < s at hs
  have hh := le_of_abs_le (hexp s hs)
  have hlow := hbounded s hs
  change M+E+1 ≤ ∑ i,(a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖ at hbig
  linarith

/-- The literal finite prime menu threshold is attained, even if the
    signed Euler expansion has an arbitrary uniformly bounded remainder. -/
theorem finite_prime_signal_of_actual_log {ι κ : Type*} [Fintype ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (ha : 0 < ∑ i,(a i:ℝ))
    (p d : κ → ℝ) (D E : ℝ) (hD : 0 ≤ D)
    (hp : ∀ j, 2 ≤ p j) (hd : ∀ j, |d j| ≤ D)
    (hexp : ∀ s : ℝ, 1 < s →
      |(∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
        (∑' j, (d j)^2/(p j)^s)| ≤ E)
    (L : ℝ) :
    ∃ S : Finset κ, L < ∑ j ∈ S, |d j| *Real.log (p j)/(p j+1) := by
  by_contra! h
  apply nonSummable_prime_signal_of_actual_log K a ha p d D E hD hp hd hexp
  exact summable_of_sum_le (fun j => div_nonneg
    (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith [hp j])))
    (by linarith [hp j])) h

#print axioms square_signal_le_weight
#print axioms nonSummable_prime_signal_of_actual_log
#print axioms finite_prime_signal_of_actual_log
end Nightfall.V21.Dedekind
```


## EulerTail.lean
```lean
import PrimeDivergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Filter
open scoped BigOperators
namespace Nightfall.V21.Dedekind

/-- Telescoping comparison for all integers p≥2, so also for the primes.
    This does not require a prime-distribution result. -/
theorem reciprocal_telescoping (N : ℕ) :
    (∑ n ∈ range N, (1/((n:ℝ)+1)-1/((n:ℝ)+2))) = 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem reciprocal_majorant (n : ℕ) :
    1/(((n:ℝ)+2)*((n:ℝ)+1)) =
      1/((n:ℝ)+1)-1/((n:ℝ)+2) := by
  have ha : (n:ℝ)+1 ≠ 0 := by positivity
  have hb : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

theorem reciprocal_majorant_summable :
    Summable (fun n : ℕ => 1/(((n:ℝ)+2)*((n:ℝ)+1))) ∧
      (∑' n : ℕ, 1/(((n:ℝ)+2)*((n:ℝ)+1))) ≤ 1 := by
  have hnonneg (n : ℕ) : 0 ≤ 1/(((n:ℝ)+2)*((n:ℝ)+1)) := by positivity
  have hbound (s : Finset ℕ) :
      (∑ n ∈ s, 1/(((n:ℝ)+2)*((n:ℝ)+1))) ≤ 1 := by
    have hs : s ⊆ range (s.sup id+1) := by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
    calc
      _ ≤ ∑ n ∈ range (s.sup id+1), 1/(((n:ℝ)+2)*((n:ℝ)+1)) :=
        sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hnonneg i)
      _ = 1-1/((↑(s.sup id+1):ℝ)+1) := by
        simp_rw [reciprocal_majorant]
        exact reciprocal_telescoping _
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hsum := summable_of_sum_le hnonneg hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- One local higher-power sum is geometric after dropping 1/k.
    The final expression is the reciprocal telescoping majorant. -/
theorem geometric_local_majorant (n : ℕ) :
    Summable (fun k : ℕ => (1/((n:ℝ)+2))^(k+2)) ∧
    (∑' k : ℕ, (1/((n:ℝ)+2))^(k+2)) = 1/(((n:ℝ)+2)*((n:ℝ)+1)) := by
  let q := 1/((n:ℝ)+2)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq : q < 1 := by
    dsimp [q]
    apply (div_lt_one (by positivity : 0 < (n:ℝ)+2)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgeom := (hasSum_geometric_of_lt_one hq₀ hq).mul_right (q^2)
  have hh : HasSum (fun k : ℕ => q^(k+2)) (1/(((n:ℝ)+2)*((n:ℝ)+1))) := by
    convert hgeom using 1
    · ext k
      rw [pow_add]
    · dsimp [q]
      field_simp [show (n:ℝ)+1 ≠ 0 by positivity, show (n:ℝ)+2 ≠ 0 by positivity] <;> ring_nf
      field_simp [show (1+(n:ℝ)) ≠ 0 by positivity] <;> ring
  exact ⟨hh.summable, hh.tsum_eq⟩

/-- Bounded permutation characters on all higher powers give a UNIFORM
    absolutely summable logarithmic tail with constant D, even on the
    whole set of integers p≥2. Coefficients can be zero at composites. -/
theorem bounded_euler_higher_powers (b : ℕ → ℕ → ℝ) (D s : ℝ)
    (hD : 0 ≤ D) (hs : 1 ≤ s) (hb : ∀ n k, |b n k| ≤ D) :
    (∀ n, Summable (fun k : ℕ => |b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))|)) ∧
    Summable (fun n : ℕ => ∑' k : ℕ,
      |b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))|) ∧
    (∑' n : ℕ, ∑' k : ℕ,
      |b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))|) ≤ D := by
  let f := fun (n k : ℕ) =>
    |b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))|
  let q := fun n : ℕ => 1/((n:ℝ)+2)
  have hmajor (n k : ℕ) : f n k ≤ D*(q n)^(k+2) := by
    have hp : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hk : 0 < (k:ℝ)+2 := by positivity
    have he : (↑(k+2):ℝ) ≤ ((k:ℝ)+2)*s := by push_cast; nlinarith
    have hp' : 0 < (n:ℝ)+2 := by positivity
    have hre : ((n:ℝ)+2)^(k+2) ≤ ((n:ℝ)+2)^(((k:ℝ)+2)*s) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp he
    have hden : 0 < ((n:ℝ)+2)^(k+2) := by positivity
    have hden' : ((n:ℝ)+2)^(k+2) ≤ ((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2) := by
      apply hre.trans
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    unfold f q
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))]
    calc
      _ ≤ D/((n:ℝ)+2)^(k+2) := div_le_div₀ hD (hb n k) hden hden'
      _ = D * (1/((n:ℝ)+2))^(k+2) := by rw [div_pow, one_pow, div_eq_mul_inv, one_div]
  have hsum (n : ℕ) : Summable (f n) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) (hmajor n)
      ((geometric_local_majorant n).1.mul_left D)
  have hlocal (n : ℕ) : (∑' k, f n k) ≤ D*(1/(((n:ℝ)+2)*((n:ℝ)+1))) := by
    have h := (hsum n).tsum_le_tsum (hmajor n) ((geometric_local_majorant n).1.mul_left D)
    rwa [tsum_mul_left,(geometric_local_majorant n).2] at h
  have htotal : Summable (fun n => ∑' k, f n k) :=
    Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun k => abs_nonneg _)) hlocal
      (reciprocal_majorant_summable.1.mul_left D)
  refine ⟨hsum, htotal, ?_⟩
  have h := htotal.tsum_le_tsum hlocal (reciprocal_majorant_summable.1.mul_left D)
  rw [tsum_mul_left] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left reciprocal_majorant_summable.2 hD)

#print axioms reciprocal_telescoping
#print axioms reciprocal_majorant_summable
#print axioms geometric_local_majorant
#print axioms bounded_euler_higher_powers
end Nightfall.V21.Dedekind
```


## OrbitEulerBridge.lean
```lean
import EulerTail

open Finset Filter NumberField
open scoped BigOperators Topology
namespace Nightfall.V21.Dedekind

/-- Signed higher Euler-power tail is bounded in absolute value by the
    same uniform majorant; no complex analytic or Galois hypotheses. -/
theorem signed_euler_tail_bound (b : ℕ → ℕ → ℝ) (D s : ℝ)
    (hD : 0 ≤ D) (hs : 1 ≤ s) (hb : ∀ n k, |b n k| ≤ D) :
    |∑' n : ℕ, ∑' k : ℕ,
      b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))| ≤ D := by
  let f := fun (n k : ℕ) => b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))
  obtain ⟨h1,h2,h3⟩ := bounded_euler_higher_powers b D s hD hs hb
  have hh (n : ℕ) : |∑' k, f n k| ≤ ∑' k, |f n k| := by
    rw [← Real.norm_eq_abs, ← show (∑' k, ‖f n k‖) = ∑' k, |f n k| by simp [Real.norm_eq_abs]]
    exact norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using h1 n)
  have houter : Summable (fun n => ‖∑' k, f n k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hh n) h2
  have houter_abs : Summable (fun n => |∑' k, f n k|) := by
    simpa [Real.norm_eq_abs] using houter
  have hbound : (∑' n, |∑' k, f n k|) ≤ ∑' n, ∑' k, |f n k| :=
    houter_abs.tsum_le_tsum hh h2
  change |∑' n, ∑' k, f n k| ≤ D
  have hfirst : |∑' n, ∑' k, f n k| ≤ ∑' n, |∑' k, f n k| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm houter
  exact hfirst.trans (hbound.trans h3)

/-- Genuine arithmetic endpoint: with the exact orbit-field logarithmic
    Euler-product identity, the finite prime signal follows purely from
    Mathlib's class-number residue, Burnside, and the uniform higher-power
    bound. No Chebotarev distribution assumption occurs. The remaining E
    only bounds finitely many ramified-prime log factors. -/
theorem finite_menu_from_orbit_euler {G X Y ι : Type*} [Group G] [Fintype G]
    [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] [Fintype ι]
    (hdist : ∃ g : G, fixedCount X g ≠ fixedCount Y g)
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (horbit : ∑ i, a i = poleMultiplicity G X Y)
    (d : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (D B E : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hd : ∀ n, |d n| ≤ D) (hb : ∀ n k, |b n k| ≤ B)
    (r : ℝ → ℝ) (hr : ∀ s : ℝ, 1 < s → |r s| ≤ E)
    (hEuler : ∀ s : ℝ, 1 < s →
      (∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) =
       (∑' n : ℕ, (d n)^2/((n:ℝ)+2)^s) +
       (∑' n : ℕ, ∑' k : ℕ, b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))) + r s)
    (L : ℝ) :
    ∃ P : Finset ℕ, L < ∑ n ∈ P, |d n| * Real.log ((n:ℝ)+2)/((n:ℝ)+3) := by
  have hpos := poleMultiplicity_pos hdist
  rw [← horbit] at hpos
  have ha : 0 < ∑ i,(a i:ℝ) := by exact_mod_cast hpos
  have hexp (s : ℝ) (hs : 1 < s) :
      |(∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) -
        (∑' n : ℕ, (d n)^2/((n:ℝ)+2)^s)| ≤ B+E := by
    rw [hEuler s hs]
    have heq : (∑' n : ℕ, (d n)^2/((n:ℝ)+2)^s) +
        (∑' n : ℕ, ∑' k : ℕ, b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))) + r s -
        (∑' n : ℕ, (d n)^2/((n:ℝ)+2)^s) =
        (∑' n : ℕ, ∑' k : ℕ, b n k/(((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))) + r s := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (signed_euler_tail_bound b B s hB hs.le hb) (hr s hs))
  obtain ⟨P,hP⟩ := finite_prime_signal_of_actual_log K a ha
    (fun n : ℕ => (n:ℝ)+2) d D (B+E) hD (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) hd hexp L
  exact ⟨P,by norm_num [add_assoc] at hP ⊢; exact hP⟩

#print axioms signed_euler_tail_bound
#print axioms finite_menu_from_orbit_euler
end Nightfall.V21.Dedekind
```


## FrobeniusMenu.lean
```lean
import OrbitEulerBridge

open Finset NumberField
open scoped BigOperators
namespace Nightfall.V21.Dedekind

variable {G X Y : Type*} [Group G] [Fintype G]
  [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]

theorem fixedCount_le (g : G) :
    fixedCount X g ≤ Nat.card X :=
  Nat.card_le_card_of_injective (fun a : MulAction.fixedBy X g => (a:X))
    Subtype.val_injective

/-- Literal difference of permutation character values, with a uniform
    bound derived from cardinalities, no coefficient assumption. -/
noncomputable def charDifference (X Y : Type*) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (g : G) : ℝ :=
  (fixedCount X g:ℝ)-(fixedCount Y g:ℝ)

theorem charDifference_abs_bound (g : G) :
    |charDifference X Y g| ≤ (Nat.card X:ℝ) + (Nat.card Y:ℝ) := by
  unfold charDifference
  have h1 : (fixedCount X g:ℝ) ≤ Nat.card X := by exact_mod_cast fixedCount_le (X := X) g
  have h2 : (fixedCount Y g:ℝ) ≤ Nat.card Y := by exact_mod_cast fixedCount_le (X := Y) g
  apply abs_le.mpr
  constructor <;> linarith [show 0 ≤ (fixedCount X g:ℝ) by positivity,
    show 0 ≤ (fixedCount Y g:ℝ) by positivity]

noncomputable def frobeniusDifference (X Y : Type*) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (Frob : ℕ → G) (good : ℕ → Prop) (n : ℕ) : ℝ := by
  classical
  exact if good n then charDifference X Y (Frob n) else 0

noncomputable def frobeniusSquare (X Y : Type*) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (Frob : ℕ → G) (good : ℕ → Prop) (n k : ℕ) : ℝ := by
  classical
  exact if good n then (charDifference X Y (Frob n ^ (k+2)))^2 else 0

/-- The actual finite prime-menu conclusion for G-set character traces
    with composite/ramified places masked out. All bounds and the signed
    positive pole coefficient are proved, not supplied as hypotheses.
    Still required: identify these traces with the exact log Euler factors
    of the orbit fields, including the bounded ramified remainder. -/
theorem finite_menu_from_actual_frobenius {ι : Type*} [Fintype ι]
    (hdist : ∃ g : G, fixedCount X g ≠ fixedCount Y g)
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (a : ι → ℤ) (horbit : ∑ i, a i = poleMultiplicity G X Y)
    (Frob : ℕ → G) (good : ℕ → Prop) (E : ℝ)
    (r : ℝ → ℝ) (hr : ∀ s : ℝ, 1 < s → |r s| ≤ E)
    (hEuler : ∀ s : ℝ, 1 < s →
      (∑ i, (a i:ℝ)*Real.log ‖dedekindZeta (K i) (s:ℂ)‖) =
       (∑' n : ℕ, (frobeniusDifference X Y Frob good n)^2/((n:ℝ)+2)^s) +
       (∑' n : ℕ, ∑' k : ℕ, frobeniusSquare X Y Frob good n k /
          (((n:ℝ)+2)^(((k:ℝ)+2)*s)*((k:ℝ)+2))) + r s)
    (L : ℝ) :
    ∃ P : Finset ℕ, L < ∑ n ∈ P, |frobeniusDifference X Y Frob good n| *
      Real.log ((n:ℝ)+2)/((n:ℝ)+3) := by
  classical
  let D : ℝ := (Nat.card X:ℝ)+(Nat.card Y:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd (n : ℕ) : |frobeniusDifference X Y Frob good n| ≤ D := by
    unfold frobeniusDifference
    split_ifs
    · exact charDifference_abs_bound (Frob n)
    · simpa using hD
  have hb (n k : ℕ) : |frobeniusSquare X Y Frob good n k| ≤ D^2 := by
    unfold frobeniusSquare
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (charDifference_abs_bound _) _
    · simpa using sq_nonneg D
  exact finite_menu_from_orbit_euler hdist K a horbit
    (frobeniusDifference X Y Frob good) (frobeniusSquare X Y Frob good)
    D (D^2) E hD (sq_nonneg D) hd hb r hr hEuler L

#print axioms fixedCount_le
#print axioms charDifference_abs_bound
#print axioms finite_menu_from_actual_frobenius
end Nightfall.V21.Dedekind
```


## DedekindAudit.lean
```lean
import BurnsideBridge
import PoleLog
import PrimeDivergence
import EulerTail
import OrbitEulerBridge
import FrobeniusMenu

#print axioms Nightfall.V21.Dedekind.fixedCount_prod
#print axioms Nightfall.V21.Dedekind.fixedCount_sum
#print axioms Nightfall.V21.Dedekind.squared_character_orbit_identity
#print axioms Nightfall.V21.Dedekind.poleMultiplicity_pos
#print axioms Nightfall.V21.Dedekind.actual_dedekind_log_balance
#print axioms Nightfall.V21.Dedekind.actual_family_log_balance
#print axioms Nightfall.V21.Dedekind.actual_family_log_divergence
#print axioms Nightfall.V21.Dedekind.square_signal_le_weight
#print axioms Nightfall.V21.Dedekind.nonSummable_prime_signal_of_actual_log
#print axioms Nightfall.V21.Dedekind.finite_prime_signal_of_actual_log
#print axioms Nightfall.V21.Dedekind.reciprocal_telescoping
#print axioms Nightfall.V21.Dedekind.reciprocal_majorant
#print axioms Nightfall.V21.Dedekind.reciprocal_majorant_summable
#print axioms Nightfall.V21.Dedekind.geometric_local_majorant
#print axioms Nightfall.V21.Dedekind.bounded_euler_higher_powers
#print axioms Nightfall.V21.Dedekind.signed_euler_tail_bound
#print axioms Nightfall.V21.Dedekind.finite_menu_from_orbit_euler
#print axioms Nightfall.V21.Dedekind.fixedCount_le
#print axioms Nightfall.V21.Dedekind.charDifference_abs_bound
#print axioms Nightfall.V21.Dedekind.finite_menu_from_actual_frobenius
```


## Replay script
```bash
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Built Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 required}"
test "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version | grep '4.34.1'
export LEAN_PATH="$PWD:$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
mkdir -p replay
while read -r m; do
  lean -j2 -o "$m.olean" "$m.lean" > "replay/$m.build.log" 2>&1
  leanchecker "$m" > "replay/$m.kernel.log" 2>&1
  echo "PASS $m"
done < MODULES.txt
lean -j2 -o DedekindAudit.olean DedekindAudit.lean > replay/DedekindAudit.build.log 2>&1
leanchecker DedekindAudit > replay/DedekindAudit.kernel.log 2>&1
python3 - <<'PY'
from pathlib import Path
import re
s=Path('replay/DedekindAudit.build.log').read_text()
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s)
expected={line.split('\t')[1] for line in Path('ENDPOINTS.tsv').read_text().splitlines()[1:]}
assert len(reports)==len(expected)==20
assert {name for name,_ in reports}==expected
for name,ax in reports:
    assert set(re.split(r'\s*,\s*',ax))-{'propext','Classical.choice','Quot.sound',''}==set(),(name,ax)
assert 'sorryAx' not in s and 'error:' not in s
print('PASS all 20 theorem axiom reports')
PY
```
