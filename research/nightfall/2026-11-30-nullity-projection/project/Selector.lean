import CubeModels

namespace Nightfall.TensorCharacterV12.Selector
open Finset
open Nightfall.TensorCharacterV12.Wave6
set_option maxHeartbeats 10000000
def flip {I : Type*} [DecidableEq I] (x : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !x j else x j

def monomial {I : Type*} (x : I → Bool) (S : Finset I) : ℝ :=
  ∏ j ∈ S, sign (x j)

noncomputable def selector {I : Type*} [DecidableEq I]
    (U : Finset I) (p : Coeff I) : Coeff I :=
  fun S => if U ⊆ S then p S else 0

theorem monomial_flip {I : Type*} [DecidableEq I]
    (x : I → Bool) (i : I) (S : Finset I) :
    monomial (flip x i) S = if i ∈ S then -monomial x S else monomial x S := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : sign (!(x i)) = -sign (x i) := by
      cases x i <;> norm_num [sign]
    have he : monomial (flip x i) (S.erase i) = monomial x (S.erase i) := by
      unfold monomial
      apply Finset.prod_congr rfl
      intro j hj
      simp [flip,(Finset.mem_erase.mp hj).1]
    have hsplit (v : I → Bool) :
        monomial v S = sign (v i) * monomial v (S.erase i) := by
      unfold monomial
      calc
        (∏ j ∈ S, sign (v j)) =
            ∏ j ∈ insert i (S.erase i), sign (v j) := by rw [Finset.insert_erase hi]
        _ = _ := Finset.prod_insert (by simp)
    calc
      monomial (flip x i) S = _ := hsplit (flip x i)
      _ = -(sign (x i) * monomial x (S.erase i)) := by
        rw [he]
        simp [flip,hneg]
      _ = -monomial x S := by rw [hsplit x]
  · rw [if_neg hi]
    unfold monomial
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [flip,hji]

theorem selector_single_eval {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (p : Coeff I) (x : I → Bool) :
    ambientEval x (selector {i} p) =
      (ambientEval x p - ambientEval (flip x i) p)/2 := by
  classical
  change (∑ S : Finset I, (if {i} ⊆ S then p S else 0) * monomial x S) =
    ((∑ S : Finset I, p S * monomial x S) -
      (∑ S : Finset I, p S * monomial (flip x i) S))/2
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [monomial_flip]
  by_cases hi : i ∈ S <;> simp [hi] <;> ring

theorem selector_single_bound {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) (p : Coeff I) (M : ℝ) (hp : Bounded p M) :
    Bounded (selector {i} p) M := by
  intro x
  rw [selector_single_eval,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := abs_sub_le (ambientEval x p) 0 (ambientEval (flip x i) p)
  simp only [sub_zero,zero_sub,abs_neg] at h
  linarith [hp x,hp (flip x i)]

theorem selector_insert {I : Type*} [DecidableEq I]
    (i : I) (U : Finset I) (p : Coeff I) :
    selector (insert i U) p = selector {i} (selector U p) := by
  funext S
  by_cases hi : i ∈ S <;> by_cases hu : U ⊆ S <;>
    simp [selector,Finset.insert_subset_iff,hi,hu]

theorem selector_bound {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (p : Coeff I) (M : ℝ) (hp : Bounded p M) :
    Bounded (selector U p) M := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have h : selector ∅ p = p := by
      funext S
      change (if (∅ : Finset I) ⊆ S then p S else 0) = p S
      rw [if_pos (Finset.empty_subset S)]
    rw [h]
    exact hp
  | insert i U hi ih =>
    rw [selector_insert]
    exact selector_single_bound i _ M ih

theorem monomial_abs {I : Type*} [DecidableEq I]
    (x : I → Bool) (S : Finset I) : |monomial x S| = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | insert i S hi ih =>
    have hsign : |sign (x i)| = 1 := by
      cases x i <;> norm_num [sign]
    unfold monomial at *
    rw [Finset.prod_insert hi,abs_mul,hsign,ih,mul_one]

theorem deletion_ambient_eval {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) (U C : Finset I) (p : Coeff I) :
    ambientEval x (deletion U C p) =
      ∑ V : Finset I, if U ⊆ V then p V * monomial x (V \ C) else 0 := by
  classical
  change (∑ S : Finset I, (∑ V : Finset I,
    if U ⊆ V ∧ V \ C = S then p V else 0) * monomial x S) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V _
  by_cases hv : U ⊆ V
  · rw [if_pos hv,Finset.sum_eq_single (V \ C)]
    · simp [hv]
    · intro S _ hS
      have hn : ¬ (U ⊆ V ∧ V \ C = S) := fun h => hS h.2.symm
      rw [if_neg hn,zero_mul]
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro S _
    simp [hv]

theorem deletion_selector_identity {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) (U C : Finset I) (hCU : C ⊆ U) (p : Coeff I) :
    ambientEval x (deletion U C p) * monomial x C = ambientEval x (selector U p) := by
  classical
  rw [deletion_ambient_eval,Finset.sum_mul]
  change (∑ V : Finset I, (if U ⊆ V then p V * monomial x (V \ C) else 0)
    * monomial x C) = ∑ V : Finset I, (if U ⊆ V then p V else 0) * monomial x V
  apply Finset.sum_congr rfl
  intro V _
  by_cases hv : U ⊆ V
  · simp only [if_pos hv]
    have hprod : monomial x (V \ C) * monomial x C = monomial x V := by
      unfold monomial
      exact Finset.prod_sdiff (s₁ := C) (s₂ := V) (f := fun i => sign (x i)) (hCU.trans hv)
    rw [mul_assoc,hprod]
  · simp [hv]

theorem deletion_bound {I : Type*} [Fintype I] [DecidableEq I]
    (U C : Finset I) (hCU : C ⊆ U) (p : Coeff I) (M : ℝ)
    (hp : Bounded p M) : Bounded (deletion U C p) M := by
  intro x
  have h := congrArg abs (deletion_selector_identity x U C hCU p)
  rw [abs_mul,monomial_abs,mul_one] at h
  rw [h]
  exact selector_bound U p M hp x

end Nightfall.TensorCharacterV12.Selector
