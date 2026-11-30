import BaseModels

namespace Nightfall.TensorCharacterV12
open Finset
set_option maxHeartbeats 5000000
theorem threshold_card {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t H : ℝ)
    (hH : (∑ a, rootInfluence A g a) ≤ H) :
    ((selected A g t).card : ℝ)*t ≤ H := by
  classical
  have h1 : (selected A g t).card • t ≤ ∑ a ∈ selected A g t, rootInfluence A g a := by
    apply Finset.card_nsmul_le_sum
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  rw [nsmul_eq_mul] at h1
  exact h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => Real.sqrt_nonneg _)).trans hH)

theorem threshold_energy {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (t H : ℝ)
    (ht : 0 ≤ t) (hH : (∑ a, rootInfluence A g a) ≤ H) :
    (∑ S ∈ omitted A g t, (g S)^2) ≤ t*H := by
  classical
  let U : Finset I := univ.filter (fun a => a ∉ selected A g t)
  let light : I → Finset (Finset I) := fun a => A.filter (fun S => a ∈ S)
  have hs : omitted A g t ⊆ U.biUnion light := by
    intro S hS
    have hm := Finset.mem_filter.mp hS
    have hx : ∃ a ∈ S, a ∉ selected A g t := by
      by_contra! h
      exact hm.2 (fun a ha => h a ha)
    obtain ⟨a, ha, hna⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩, Finset.mem_filter.mpr ⟨hm.1, ha⟩⟩
  have hu : ∀ V : Finset I, (∑ S ∈ V.biUnion light, (g S)^2) ≤
      ∑ a ∈ V, ∑ S ∈ light a, (g S)^2 := by
    intro V
    induction V using Finset.induction_on with
    | empty => simp
    | @insert a V ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h := Finset.sum_union_inter (s₁ := light a) (s₂ := V.biUnion light) (f := fun S => (g S)^2)
      have hn : 0 ≤ ∑ S ∈ light a ∩ V.biUnion light, (g S)^2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
  have hlight : ∀ a ∈ U, (∑ S ∈ light a, (g S)^2) ≤ t * rootInfluence A g a := by
    intro a ha
    have ha' : rootInfluence A g a < t := by
      have h := (Finset.mem_filter.mp ha).2
      by_contra! h'
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    have h0 : 0 ≤ influence A g a := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (rootInfluence A g a)^2 = influence A g a := Real.sq_sqrt h0
    change influence A g a ≤ _
    rw [← hsq, pow_two]
    exact mul_le_mul_of_nonneg_right ha'.le (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ S ∈ U.biUnion light, (g S)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ a ∈ U, ∑ S ∈ light a, (g S)^2 := hu U
    _ ≤ ∑ a ∈ U, t*rootInfluence A g a := Finset.sum_le_sum hlight
    _ = t * ∑ a ∈ U, rootInfluence A g a := by rw [Finset.mul_sum]
    _ ≤ t*H := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => Real.sqrt_nonneg _)).trans hH) ht

theorem fiber_energy {A G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset A) (z : A → G) (b : A → ℝ) (K : ℕ)
    (hK : ∀ v, (S.filter (fun a => z a = v)).card ≤ K) :
    (∑ v : G, (fiber S z b v)^2) ≤ (K : ℝ) * ∑ a ∈ S, (b a)^2 := by
  classical
  calc
    _ ≤ ∑ v : G, (K : ℝ) * ∑ a ∈ S.filter (fun a => z a = v), (b a)^2 := by
      apply Finset.sum_le_sum
      intro v _
      let U := S.filter (fun a => z a = v)
      have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) b
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      unfold fiber
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK v)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_fiberwise]

theorem threshold_fiber_budget {I G : Type*}
    [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (z : Finset I → G)
    (K : ℕ) (H r : ℝ) (hK0 : 0 < K) (hH0 : 0 < H) (hr : 0 < r)
    (hH : (∑ a, rootInfluence A g a) ≤ H)
    (hK : ∀ v, (A.filter (fun S => z S = v)).card ≤ K) :
    ∃ J : Finset I, (J.card : ℝ) ≤ (K : ℝ)*H^2/r ∧
      (∑ v : G, (fiber (A.filter (fun S => ¬ S ⊆ J)) z g v)^2) ≤ r := by
  classical
  let t : ℝ := r / ((K : ℝ)*H)
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK0
  have ht : 0 < t := div_pos hr (mul_pos hK' hH0)
  have hden : (K : ℝ)*H ≠ 0 := ne_of_gt (mul_pos hK' hH0)
  have heq : t*((K : ℝ)*H) = r := div_mul_cancel₀ r hden
  refine ⟨selected A g t, ?_, ?_⟩
  · have hcard := threshold_card A g t H hH
    apply (le_div_iff₀ hr).2
    have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (K : ℝ)*H by positivity)
    calc
      _ = (((selected A g t).card : ℝ)*t)*((K : ℝ)*H) := by rw [mul_assoc, heq]
      _ ≤ H*((K : ℝ)*H) := h
      _ = _ := by ring
  · have hsub : ∀ v, ((omitted A g t).filter (fun S => z S = v)).card ≤ K := by
      intro v
      apply (Finset.card_le_card ?_).trans (hK v)
      intro S hs
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩
    change (∑ v : G, (fiber (omitted A g t) z g v)^2) ≤ r
    calc
      _ ≤ (K : ℝ) * ∑ S ∈ omitted A g t, (g S)^2 := fiber_energy _ _ _ _ hsub
      _ ≤ (K : ℝ)*(t*H) := mul_le_mul_of_nonneg_left (threshold_energy A g t H ht.le hH) hK'.le
      _ = r := by calc
        _ = t*((K : ℝ)*H) := by ring
        _ = r := heq

end Nightfall.TensorCharacterV12
