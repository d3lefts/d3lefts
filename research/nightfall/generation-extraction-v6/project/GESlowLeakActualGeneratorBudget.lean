import GESlowLeakWynerCeiling

namespace Nightfall.GEv6
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Mixture
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nonempty A]

/-- Every candidate cost in the finite-generator infimum is nonnegative. -/
theorem finite_wyner_cost_nonnegative (p : (I → A) → ℝ) :
    ∀ a ∈ wynerSet p, 0 ≤ a := by
  rintro a ⟨k,w,Q,hw0,hw1,hQ0,hQ1,hp,rfl⟩
  have hk : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    subst k
    simp at hw1
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := info_nonneg Q hQ0 hQ1 (Fintype.card I) ∅ w (by simp) hw0
  exact (info_empty Q w) ▸ h

/-- A fixed finite latent supplies an admissible upper bound on the
optimized Wyner cost without assuming attainment of the infimum. -/
theorem actual_finite_generator_wyner_upper {T : Type} [Fintype T]
    (p : (I → A) → ℝ) (w : T → ℝ) (Q : T → I → A → ℝ)
    (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (hQ0 : ∀ θ i a, 0 ≤ Q θ i a) (hQ1 : ∀ θ i, ∑ a, Q θ i a = 1)
    (hp : ∀ x, p x = ∑ θ, w θ * prodMass (Q θ) x) :
    0 ≤ mutInfo Q w ∧ wynerGen p ≤ mutInfo Q w := by
  classical
  let e := (Fintype.equivFin T).symm
  let v : Fin (Fintype.card T) → ℝ := fun θ => w (e θ)
  let P : Fin (Fintype.card T) → I → A → ℝ := fun θ => Q (e θ)
  have hv1 : ∑ θ, v θ = 1 := (Equiv.sum_comp e w).trans hw1
  have hP1 : ∀ θ i, ∑ a, P θ i a = 1 := fun θ i => hQ1 (e θ) i
  have hp' : ∀ x, p x = ∑ θ, v θ * prodMass (P θ) x := by
    intro x
    exact (hp x).trans (Equiv.sum_comp e (fun θ => w θ * prodMass (Q θ) x)).symm
  have hinfo : mutInfo Q w = mutInfo P v := by
    rw [mutInfo_eq Q hQ1 w hw1,mutInfo_eq P hP1 v hv1]
    congr 1
    · congr 1
      funext x
      exact (hp x).symm.trans (hp' x)
    · exact (Equiv.sum_comp e (fun θ => w θ * Hent (prodMass (Q θ)))).symm
  have hmem : mutInfo Q w ∈ wynerSet p :=
    ⟨Fintype.card T,v,P,fun θ => hw0 (e θ),hv1,fun θ i a => hQ0 (e θ) i a,hP1,hp',hinfo⟩
  refine ⟨finite_wyner_cost_nonnegative p _ hmem, ?_⟩
  rw [← wynerCI_eq_wynerGen]
  exact csInf_le ⟨0,finite_wyner_cost_nonnegative p⟩ hmem

/-- The manuscript's rounded observation budget for the actual latent
charge, rather than an assumed upper bound on Wyner common information. -/
theorem slow_leak_actual_generator_budget {T : Type} [Fintype T]
    (p : (I → A) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (w : T → ℝ) (Q : T → I → A → ℝ)
    (hw0 : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1)
    (hQ0 : ∀ θ i a, 0 ≤ Q θ i a) (hQ1 : ∀ θ i, ∑ a, Q θ i a = 1)
    (hp : ∀ x, p x = ∑ θ, w θ * prodMass (Q θ) x)
    (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ObservationCostAt p d δ ⌈slowLeakPrefactor d δ * (1+mutInfo Q w)⌉₊ := by
  obtain ⟨hJ,hCW⟩ := actual_finite_generator_wyner_upper p w Q hw0 hw1 hQ0 hQ1 hp
  exact slow_leak_literal_wyner_depth p hp0 hp1 d hd δ hδ hδ1 _ hJ hCW

end
end Nightfall.GEv6
