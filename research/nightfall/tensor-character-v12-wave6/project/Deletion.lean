import Models

namespace Nightfall.TensorCharacterV12.Wave6
open Finset
set_option maxHeartbeats 10000000
theorem primitive_small {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (h₂ : ∀ x : G, x+x=0) (hn : ∀ i, f i ≠ 0)
    (hi : Function.Injective f) (S : Finset I) (hs : S.card ≤ 2) :
    Primitive f S := by
  classical
  intro C hCS hne hz
  have hcard := Finset.card_le_card hCS
  have hpos := Finset.card_pos.mpr hne
  have hc : C.card = 1 ∨ C.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
    exact hn a (by simpa using hz)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have he : f a+f b = 0 := by simpa [Finset.sum_insert,hab] using hz
    have hEq : f a = f b := add_right_cancel (he.trans (h₂ (f b)).symm)
    exact hab (hi hEq)

theorem project_degree {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p : Coeff I) (h : ℕ) (hp : Degree p h) :
    Degree (project f p) h := by
  intro S hs
  change (if Primitive f S then p S else 0) = 0
  rw [hp S hs]
  split_ifs <;> rfl

theorem project_primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p : Coeff I) : PrimitiveCoeffs f (project f p) := by
  intro S hs
  change (if Primitive f S then p S else 0) = 0
  rw [if_neg hs]

theorem deletion_degree {I : Type*} [Fintype I] [DecidableEq I]
    (U C : Finset I) (hCU : C ⊆ U) (hc : 3 ≤ C.card)
    (p : Coeff I) (h : ℕ) (hp : Degree p (h+3)) :
    Degree (deletion U C p) h := by
  classical
  intro S hS
  change (∑ V : Finset I, if U ⊆ V ∧ V \ C = S then p V else 0) = 0
  apply Finset.sum_eq_zero
  intro V _
  split_ifs with hv
  · have hsub := hCU.trans hv.1
    have he := Finset.card_sdiff_add_card_eq_card hsub
    rw [hv.2] at he
    exact hp V (by omega)
  · rfl

theorem deletion_code {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (chi : G → ℝ)
    (U C : Finset I) (hCU : C ⊆ U) (hz : ∑ i ∈ C, f i = 0)
    (p : Coeff I) :
    codeEval f chi (deletion U C p) =
      ∑ V : Finset I, if U ⊆ V then p V*chi (∑ i ∈ V,f i) else 0 := by
  classical
  change (∑ S : Finset I, (∑ V : Finset I,
    if U ⊆ V ∧ V \ C = S then p V else 0)*chi (∑ i ∈ S,f i)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  by_cases hv : U ⊆ V
  · rw [if_pos hv]
    rw [Finset.sum_eq_single (V \ C)]
    · simp only [hv,true_and,ite_eq_left,rfl]
      have hs := Finset.sum_sdiff (s₁ := C) (s₂ := V) (f := f) (hCU.trans hv)
      rw [hz,add_zero] at hs
      rw [hs]
    · intro S _ hS
      have hn : ¬ (U ⊆ V ∧ V \ C = S) := fun h => hS h.2.symm
      rw [if_neg hn,zero_mul]
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro S _
    simp [hv]

theorem remainder_degree {I T : Type*} [Fintype I] [DecidableEq I]
    (A : Finset T) (U C : T → Finset I) (w : T → ℝ)
    (hC : ∀ t ∈ A, C t ⊆ U t ∧ 3 ≤ (C t).card)
    (p : Coeff I) (h : ℕ) (hp : Degree p (h+3)) :
    Degree (remainder A U C w p) h := by
  classical
  intro S hS
  unfold remainder
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro t ht
  rw [deletion_degree (U t) (C t) (hC t ht).1 (hC t ht).2 p h hp S hS,mul_zero]

theorem remainder_code {I G T : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (chi : G → ℝ)
    (A : Finset T) (U C : T → Finset I) (w : T → ℝ)
    (hC : ∀ t ∈ A, C t ⊆ U t ∧ (∑ i ∈ C t,f i) = 0)
    (p : Coeff I) (h : ℕ) (hp : Degree p h)
    (hw : ∀ S : Finset I, S.card ≤ h →
      (∑ t ∈ A, if U t ⊆ S then w t else 0) =
        if Primitive f S then 0 else 1) :
    codeEval f chi (remainder A U C w p) =
      codeEval f chi p - codeEval f chi (project f p) := by
  classical
  unfold remainder
  rw [LinearMap.sum_apply,map_sum]
  have he : (∑ t ∈ A, codeEval f chi ((w t • deletion (U t) (C t)) p)) =
      ∑ t ∈ A, w t*(∑ S : Finset I,
        if U t ⊆ S then p S*chi (∑ i ∈ S,f i) else 0) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,
      deletion_code f chi (U t) (C t) (hC t ht).1 (hC t ht).2 p]
  rw [he]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ S : Finset I, ∑ t ∈ A, w t*(if U t ⊆ S then p S*chi (∑ i ∈ S,f i) else 0)) =
    (∑ S : Finset I, p S*chi (∑ i ∈ S,f i)) -
      ∑ S : Finset I,(if Primitive f S then p S else 0)*chi (∑ i ∈ S,f i)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S.card ≤ h
  · have hterm : (∑ t ∈ A, w t*(if U t ⊆ S then p S*chi (∑ i ∈ S,f i) else 0)) =
        (∑ t ∈ A, if U t ⊆ S then w t else 0)*(p S*chi (∑ i ∈ S,f i)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> simp
    rw [hterm,hw S hS]
    split_ifs <;> ring
  · have hz := hp S (by omega)
    simp [hz]

end Nightfall.TensorCharacterV12.Wave6
