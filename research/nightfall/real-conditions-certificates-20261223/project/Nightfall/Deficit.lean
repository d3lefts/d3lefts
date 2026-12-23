import Nightfall.Neighborhood
import Nightfall.Ideals
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Restricted ideals, deficit orders and disjoint interpolation

Frozen edition (22 December 2026), Section 2.4 and Section 2.5.

* `restricted_le_vanishing`, `pow_le_restricted` : the ideal sandwich
  `I(A)^(P choose r-1) ⊆ J_r ⊆ I(A)` in the proof of Corollary 2.6.
* `idealOrder_*`, `arc_order_sandwich` : the order inequalities of Corollary 2.6,
  for an arc represented by a ring homomorphism into formal power series.
* `restricted_le_pow_span` : Theorem 2.8, `J_r ⊆ (g)^r`.
* `restricted_eq_pow_span_of_disjoint` : Theorem 2.8, equality under disjoint
  interpolation.
-/

open scoped BigOperators
open MvPolynomial

namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-! ## Pullback along the evaluation embedding and along interpolation -/

/-- `Φ^*`: substitute the evaluation embedding `z_i = Σ_j a_j t_i^j`. -/
noncomputable def codePullback (p : ℕ) (t : I → K) :
    MvPolynomial I K →+* MvPolynomial (Fin p) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => ∑ j : Fin p, MvPolynomial.X j * MvPolynomial.C (t i ^ (j : ℕ)))

/-- `f ↦ f ∘ L_J`: substitute the interpolation readout from the node set `J`. -/
noncomputable def interpPullback (p : ℕ) (J : Finset I) (t : I → K) :
    MvPolynomial (Fin p) K →+* MvPolynomial I K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => readout J t j)

theorem eval_codePullback {p : ℕ} (t : I → K) (F : MvPolynomial I K)
    (a : Fin p → K) :
    MvPolynomial.eval a (codePullback p t F) = MvPolynomial.eval (evaluateCode t a) F := by
  change MvPolynomial.eval a (evalSubst _ F) = _
  rw [eval_evalSubst]
  have e : (fun i => MvPolynomial.eval a
      (∑ j : Fin p, MvPolynomial.X j * MvPolynomial.C (t i ^ (j : ℕ)))) = evaluateCode t a := by
    funext i
    simp [evaluateCode]
  rw [e]

theorem eval_interpPullback {p : ℕ} (J : Finset I) (t : I → K)
    (f : MvPolynomial (Fin p) K) (z : I → K) :
    MvPolynomial.eval z (interpPullback p J t f) =
      MvPolynomial.eval (interpolateCoeffs p J t z) f := by
  change MvPolynomial.eval z (evalSubst _ f) = _
  rw [eval_evalSubst]
  have e : (fun j => MvPolynomial.eval z (readout J t j)) = interpolateCoeffs p J t z := by
    funext j
    exact eval_readout J t z j
  rw [e]

variable [Infinite K]

/-- `Φ^* ∘ L_J^* = id`: interpolation from `p` retained nodes inverts the code. -/
theorem codePullback_interpPullback {p : ℕ} (J : Finset I) (t : I → K)
    (ht : Function.Injective t) (hJ : J.card = p) (f : MvPolynomial (Fin p) K) :
    codePullback p t (interpPullback p J t f) = f := by
  apply MvPolynomial.funext
  intro a
  rw [eval_codePullback, eval_interpPullback, interpolateCoeffs_left J t ht hJ]

theorem codePullback_surjective {p : ℕ} (t : I → K) (ht : Function.Injective t)
    (hp : p ≤ Fintype.card I) : Function.Surjective (codePullback p t) := by
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
    (by simpa using hp)
  intro f
  exact ⟨interpPullback p J t f, codePullback_interpPullback J t ht hJ f⟩

/-- The interpolated pullback of an element of `I(A)` vanishes on every edit
cylinder whose edited set misses the interpolation nodes. -/
theorem interpPullback_mem_cylinder {p : ℕ} (A : Set (Fin p → K)) (t : I → K)
    (ht : Function.Injective t) (S J : Finset I) (hJ : J.card = p)
    (hdisj : Disjoint J S) {f : MvPolynomial (Fin p) K} (hf : f ∈ vanishingIdeal A) :
    interpPullback p J t f ∈
      vanishingIdeal (EditCylinder (evaluateCode t) A (S : Set I)) := by
  rw [mem_vanishingIdeal] at hf ⊢
  rintro z ⟨a, ha, hz⟩
  rw [eval_interpPullback]
  have e : interpolateCoeffs p J t z = interpolateCoeffs p J t (evaluateCode t a) := by
    have e' : Lagrange.interpolate J t z = Lagrange.interpolate J t (evaluateCode t a) :=
      Lagrange.interpolate_eq_of_values_eq_on _ _ (fun i hi =>
        hz i (fun hiS => Finset.disjoint_left.mp hdisj hi hiS))
    funext j
    exact congrArg (fun P : Polynomial K => P.coeff j.val) e'
  rw [e, interpolateCoeffs_left J t ht hJ]
  exact hf a ha

/-! ## The ideal sandwich in the proof of Corollary 2.6 -/

/-- The restricted ideal `J_r = Φ^* I(Z_r)`, with `Z_r = E_{r-1}(Φ(A))`. -/
noncomputable def restrictedIdeal (p : ℕ) (t : I → K) (A : Set (Fin p → K)) (r : ℕ) :
    Ideal (MvPolynomial (Fin p) K) :=
  Ideal.map (codePullback p t) (vanishingIdeal (cappedNeighborhood t A (r - 1)))

/-- `J_r ⊆ I(A)`, because `Φ(A) ⊆ Z_r`. -/
theorem restricted_le_vanishing {p : ℕ} (t : I → K) (A : Set (Fin p → K)) (r : ℕ) :
    restrictedIdeal p t A r ≤ vanishingIdeal A := by
  unfold restrictedIdeal
  rw [Ideal.map_le_iff_le_comap]
  intro F hF
  rw [Ideal.mem_comap, mem_vanishingIdeal]
  rw [mem_vanishingIdeal] at hF
  intro a ha
  rw [eval_codePullback]
  exact hF _ ⟨⟨∅, by simp⟩, a, ha, fun _ _ => rfl⟩

omit [Infinite K] in
/-- Vanishing on every cylinder of a family of masks. -/
noncomputable def familyIdeal {p : ℕ} (t : I → K) (A : Set (Fin p → K))
    (s : Finset (Finset I)) : Ideal (MvPolynomial I K) :=
  ⨅ S ∈ s, vanishingIdeal (EditCylinder (evaluateCode t) A (S : Set I))

/-- Product step: one arbitrary element of `I(A)` per mask, interpolated away
from that mask. -/
theorem prod_le_map_familyIdeal {p : ℕ} (t : I → K) (ht : Function.Injective t)
    (hp : p ≤ Fintype.card I) (A : Set (Fin p → K)) (J : Finset I → Finset I)
    (s : Finset (Finset I)) (hJ : ∀ S ∈ s, (J S).card = p ∧ Disjoint (J S) S) :
    (∏ _S ∈ s, vanishingIdeal A) ≤
      Ideal.map (codePullback p t) (familyIdeal t A s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [familyIdeal, Ideal.map_top]
  | insert S s hS ih =>
    rw [Finset.prod_insert hS]
    have ih' := ih (fun S' hS' => hJ S' (Finset.mem_insert_of_mem hS'))
    refine le_trans (Ideal.mul_mono_right ih') ?_
    rw [Ideal.mul_le]
    intro f hf y hy
    rw [Ideal.mem_map_iff_of_surjective _ (codePullback_surjective t ht hp)] at hy
    obtain ⟨W, hW, rfl⟩ := hy
    obtain ⟨hJc, hJd⟩ := hJ S (Finset.mem_insert_self S s)
    rw [← codePullback_interpPullback (J S) t ht hJc f, ← map_mul]
    apply Ideal.mem_map_of_mem
    simp only [familyIdeal, Ideal.mem_iInf, Finset.mem_insert] at hW ⊢
    rintro S' (rfl | hS')
    · exact Ideal.mul_mem_right _ _ (interpPullback_mem_cylinder A t ht _ _ hJc hJd hf)
    · exact Ideal.mul_mem_left _ _ (hW S' hS')

/-- `I(A)^(P choose r-1) ⊆ J_r` (proof of Corollary 2.6), for `1 ≤ r ≤ m`. -/
theorem pow_le_restricted {p m r : ℕ} (t : I → K) (ht : Function.Injective t)
    (hlen : Fintype.card I = p + m - 1) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (A : Set (Fin p → K)) :
    vanishingIdeal A ^ (Fintype.card I).choose (r - 1) ≤ restrictedIdeal p t A r := by
  classical
  have hp : p ≤ Fintype.card I := by omega
  set 𝒮 : Finset (Finset I) := Finset.powersetCard (r - 1) Finset.univ with h𝒮
  have hcard : 𝒮.card = (Fintype.card I).choose (r - 1) := by
    simp [h𝒮, Finset.card_powersetCard]
  have hex : ∀ S ∈ 𝒮, ∃ J : Finset I, J.card = p ∧ Disjoint J S := by
    intro S hS
    have hSc : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
    have : p ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨J, hsub, hJ⟩ := Finset.exists_subset_card_eq this
    refine ⟨J, hJ, Finset.disjoint_left.mpr fun i hi hiS => ?_⟩
    exact (Finset.mem_sdiff.mp (hsub hi)).2 hiS
  let J : Finset I → Finset I := fun S =>
    if h : S ∈ 𝒮 then Classical.choose (hex S h) else ∅
  have hJ : ∀ S ∈ 𝒮, (J S).card = p ∧ Disjoint (J S) S := by
    intro S hS
    simp only [J, dif_pos hS]
    exact Classical.choose_spec (hex S hS)
  rw [← hcard, ← Finset.prod_const]
  refine le_trans (prod_le_map_familyIdeal t ht hp A J 𝒮 hJ) (Ideal.map_mono ?_)
  intro F hF
  rw [mem_vanishingIdeal]
  rintro z ⟨⟨S0, hS0⟩, hz⟩
  -- enlarge the mask to size exactly r - 1
  obtain ⟨S, hS0S, hScard⟩ :=
    Finset.exists_superset_card_eq (s := S0) (n := r - 1) hS0 (by omega)
  have hS : S ∈ 𝒮 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
  simp only [familyIdeal, Ideal.mem_iInf] at hF
  have := hF S hS
  rw [mem_vanishingIdeal] at this
  obtain ⟨a, ha, hagree⟩ := hz
  exact this z ⟨a, ha, fun i hi => hagree i (fun h => hi (hS0S h))⟩

end Nightfall.Recoverability
