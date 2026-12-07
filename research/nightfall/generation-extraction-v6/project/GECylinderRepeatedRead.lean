import GECylinderJoint

namespace Nightfall.GEv6
open Finset Real
noncomputable section

variable {X T A : Type*} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A]

/-- A read already fixed by the reached cylinder has zero information.
Only rows of positive latent weight need to be normalized. -/
theorem fixed_cylinder_read_info_zero (C : X → Prop)
    (w : T → ℝ) (Q : T → X → ℝ) (v : T → ℝ) (R : T → X → ℝ)
    (h : CylinderJoint C w Q v R)
    (hv : ∑ t, v t = 1) (hR : ∀ t, v t ≠ 0 → ∑ x, R t x = 1)
    (c : X → A) (a : A) (hf : ∀ x, C x → c x = a) :
    generatorInfo v (observationRows c R) = 0 := by
  classical
  change ∀ t x, v t * R t x =
    (if C x then w t * Q t x else 0) / cylinderMass C w Q at h
  let delta : A → ℝ := fun y => if y=a then 1 else 0
  have hz (t : T) (ht : v t ≠ 0) (x : X) (hx : c x ≠ a) : R t x = 0 := by
    have hc : ¬ C x := fun hc => hx (hf x hc)
    have hh := h t x
    rw [if_neg hc,zero_div] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht
  have hr (t : T) (ht : v t ≠ 0) : observationRows c R t = delta := by
    funext y
    unfold observationRows sliceMass delta
    by_cases hy : y=a
    · subst y
      rw [if_pos rfl,← hR t ht]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : c x = a
      · rw [if_pos hh]
      · rw [if_neg hh,hz t ht x hh]
    · rw [if_neg hy]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hh : c x = y
      · rw [if_pos hh]
        exact hz t ht x (fun hxa => hy (hh.symm.trans hxa))
      · rw [if_neg hh]
  have hm : mixture v (observationRows c R) = delta := by
    funext y
    unfold mixture
    calc
      _ = ∑ t, v t * delta y := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : v t = 0
        · simp [ht]
        · rw [hr t ht]
      _ = delta y := by rw [← Finset.sum_mul,hv,one_mul]
  have hδ : entropy delta = 0 := by
    unfold entropy
    apply Finset.sum_eq_zero
    intro y _
    by_cases hya : y=a <;> simp [delta,hya,Real.negMulLog]
  unfold generatorInfo
  rw [hm,hδ,zero_sub,neg_eq_zero]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : v t = 0
  · simp [ht]
  · rw [hr t ht,hδ,mul_zero]

end
end Nightfall.GEv6
