import Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

abbrev Secret (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] ZMod 2

def average (f : Secret V → ℝ) : ℝ :=
  (∑ s, f s) / (Fintype.card (Secret V) : ℝ)

theorem secret_card_pos : 0 < (Fintype.card (Secret V) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Secret V)

theorem two_add_zero (v : V) : v+v=0 := by
  have h : ((1:ZMod 2)+1) • v = (0:ZMod 2) • v := by
    congr 1
    decide
  simpa [add_smul] using h

theorem character_shift (s t : Secret V) (v : V) :
    character (s+t) v = character s v * character t v := by
  unfold character
  simp only [LinearMap.add_apply]
  rcases bit_cases (s v) with h | h <;> rcases bit_cases (t v) with k | k <;>
    simp [h,k] <;> norm_num

theorem character_sum (v : V) :
    (∑ s : Secret V, character s v) = if v = 0 then (Fintype.card (Secret V) : ℝ) else 0 := by
  classical
  by_cases hv : v=0
  · simp [hv,character]
  · have ht : ∃ t : Secret V, t v ≠ 0 := by
      by_contra! h
      exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) v).mp h)
    obtain ⟨t,ht⟩ := ht
    let e : Secret V ≃ Secret V :=
      { toFun := fun s => s+t
        invFun := fun s => s-t
        left_inv := fun s => add_sub_cancel_right s t
        right_inv := fun s => sub_add_cancel s t }
    have hshift : (∑ s : Secret V, character (s+t) v) = ∑ s : Secret V, character s v :=
      Fintype.sum_equiv e _ _ (fun s => rfl)
    simp_rw [character_shift, character, if_neg ht, mul_neg, mul_one] at hshift
    rw [Finset.sum_neg_distrib] at hshift
    simp only [if_neg hv]
    linarith

theorem character_average (v : V) :
    average (fun s => character s v) = if v=0 then 1 else 0 := by
  unfold average
  rw [character_sum]
  split_ifs <;> simp [ne_of_gt (secret_card_pos (V:=V))]

theorem character_orthogonality (v w : V) :
    (∑ s : Secret V, character s v * character s w) =
      if v=w then (Fintype.card (Secret V) : ℝ) else 0 := by
  simp_rw [← character_add]
  rw [character_sum]
  have he : v+w=0 ↔ v=w := by
    constructor
    · intro h
      calc
        v = v+0 := (add_zero v).symm
        _ = v+(w+w) := by rw [two_add_zero]
        _ = w := by rw [← add_assoc, h, zero_add]
    · rintro rfl; exact two_add_zero _
  rw [he]

theorem source_sign (a : I → V) (s : Secret V) : SignCube (source a s) := by
  intro i; simp [source,character]; split <;> simp

theorem frequency_sdiff (a : I → V) (S R : Finset I) (hR : R ⊆ S) :
    frequency a (S\R) = 0 ↔ frequency a R = frequency a S := by
  have h : frequency a (S\R)+frequency a R=frequency a S := by
    exact Finset.sum_sdiff hR
  constructor
  · intro hz; simpa [hz] using h
  · intro he
    rw [he] at h
    exact add_right_cancel (h.trans (zero_add _).symm)

theorem mean_monomial (a : I → V) (S : Finset I) :
    average (fun s => ∏ i ∈ S, source a s i) =
      if frequency a S = 0 then 1 else 0 := by
  simp_rw [source_monomial]
  exact character_average _

theorem average_sum {J : Type*} (T : Finset J) (f : J → Secret V → ℝ) :
    average (fun s => ∑ i ∈ T, f i s) = ∑ i ∈ T, average (f i) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_mul (c : ℝ) (f : Secret V → ℝ) :
    average (fun s => c*f s) = c * average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

/-- Actual monomial action of A, equation (Aaction). -/
theorem additive_average_monomial (a : I → V) (S : Finset I) (x : I → ℝ) :
    average (fun s => ∏ i ∈ S, (x i+source a s i)) =
      ∑ R ∈ retained a S, ∏ i ∈ R, x i := by
  classical
  simp_rw [Finset.prod_add]
  rw [average_sum]
  simp_rw [average_mul, mean_monomial]
  rw [retained, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro R hR
  have hh := frequency_sdiff a S R (Finset.mem_powerset.mp hR)
  by_cases h : frequency a R = frequency a S
  · simp [h, hh.mpr h]
  · have h' := mt hh.mp h
    simp [h,h']

/-- Actual monomial action of D, equation (Daction). -/
theorem multiplicative_average_monomial (a : I → V) (S : Finset I) (x : I → ℝ) :
    average (fun s => ∏ i ∈ S, (x i*(1+source a s i))) =
      (multiplicity a S : ℝ) * ∏ i ∈ S, x i := by
  classical
  simp_rw [Finset.prod_mul_distrib]
  rw [average_mul]
  have h := additive_average_monomial a S (fun _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, multiplicity, mul_comm]

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def grouped (a : I → V) (p : Poly I E) (v : V) : E :=
  ∑ S : Finset I with frequency a S = v, p S

theorem grouped_eval (a : I → V) (p : Poly I E) (s : Secret V) :
    evaluate p (source a s) = ∑ v : V, character s v • grouped a p v := by
  classical
  simp only [evaluate,source_monomial,grouped,Finset.smul_sum]
  rw [← Finset.sum_fiberwise (s := univ) (g := frequency a)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_filter.mp hS).2]

/-- Parseval on the finite uniform dual, in a real Hilbert space; no
assumption on linear independence of the original labels. -/
theorem hilbert_parseval (b : V → E) :
    (∑ s : Secret V, ‖∑ v : V, character s v • b v‖^2) =
      (Fintype.card (Secret V) : ℝ) * ∑ v : V, ‖b v‖^2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.mul_sum _ _ _).symm
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, character_orthogonality]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem grouped_hilbert_energy (a : I → V) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) (hprim : primitivePolynomial a p) :
    (∑ v : V, ‖grouped a p v‖^2) ≤ (K a d : ℝ) * ∑ S, ‖p S‖^2 := by
  classical
  have hgroup (v : V) : grouped a p v = ∑ S ∈ fiber a d v, p S := by
    unfold grouped
    apply Eq.symm
    apply Finset.sum_subset
    · intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2.2⟩
    · intro S hS hn
      have hf := (Finset.mem_filter.mp hS).2
      by_cases hd : S.card ≤ d
      · by_cases hP : primitive a S
        · exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,hP,hf⟩))
        · exact hprim S hP
      · exact hp S (Nat.lt_of_not_ge hd)
  have hsum : (∑ v : V, ∑ S ∈ fiber a d v, ‖p S‖^2) ≤ ∑ S, ‖p S‖^2 := by
    let U := (univ : Finset (Finset I)).filter (fun S => S.card≤d ∧ primitive a S)
    have hF (v : V) : fiber a d v = U.filter (fun S => frequency a S=v) := by
      ext S; simp [fiber,U,and_assoc]
    simp_rw [hF]
    rw [Finset.sum_fiberwise]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ v : V, (K a d : ℝ) * ∑ S ∈ fiber a d v, ‖p S‖^2 := by
      apply Finset.sum_le_sum
      intro v _
      rw [hgroup]
      have hn := norm_sum_le (fiber a d v) (fun S => p S)
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (fiber a d v)
        (fun _ => (1:ℝ)) (fun S => ‖p S‖)
      simp only [one_mul, one_pow, Finset.sum_const,nsmul_eq_mul,mul_one] at hc
      have hK : ((fiber a d v).card : ℝ) ≤ (K a d : ℝ) := by
        exact_mod_cast Finset.le_sup (s := (univ : Finset V)) (f := fun v => (fiber a d v).card) (Finset.mem_univ v)
      have hnn := Finset.sum_nonneg (s:=fiber a d v) (f:=fun S => ‖p S‖) (fun _ _ => norm_nonneg _)
      exact (by nlinarith [norm_nonneg (∑ S ∈ fiber a d v, p S)] :
        ‖∑ S ∈ fiber a d v, p S‖^2 ≤ (∑ S ∈ fiber a d v, ‖p S‖)^2).trans
        (hc.trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    _ = (K a d : ℝ) * ∑ v : V, ∑ S ∈ fiber a d v, ‖p S‖^2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem hilbert_source_energy (a : I → V) (p : Poly I E) (d : ℕ)
    (hp : Degree d p) (hprim : primitivePolynomial a p) :
    (∑ s : Secret V, ‖evaluate p (source a s)‖^2) /
      (Fintype.card (Secret V) : ℝ) ≤ (K a d : ℝ) * ∑ S, ‖p S‖^2 := by
  simp_rw [grouped_eval]
  rw [hilbert_parseval, mul_div_cancel_left₀ _ (ne_of_gt (secret_card_pos (V:=V)))]
  exact grouped_hilbert_energy a p d hp hprim

end Hilbert
end
end Nightfall.BinaryCharacterV1
