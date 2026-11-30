import Selector

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV12.Selector
set_option maxHeartbeats 15000000

noncomputable def localOp {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (ell : Coeff I) : Coeff I →ₗ[ℝ] Coeff I :=
  ∑ C ∈ U.powerset, ell C • deletion U C

theorem monomial_square {I : Type*} [DecidableEq I]
    (x : I → Bool) (S : Finset I) :
    monomial x S * monomial x S = 1 := by
  have h := monomial_abs x S
  have hh : |monomial x S| ^ 2 = 1 := by rw [h]; norm_num
  rw [sq_abs] at hh
  simpa [pow_two] using hh

theorem deletion_eval_mul {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) (U C : Finset I) (hCU : C ⊆ U) (p : Coeff I) :
    ambientEval x (deletion U C p) =
      monomial x C * ambientEval x (selector U p) := by
  have h := deletion_selector_identity x U C hCU p
  calc
    ambientEval x (deletion U C p) =
        ambientEval x (deletion U C p) * (monomial x C * monomial x C) := by
          rw [monomial_square, mul_one]
    _ = monomial x C * (ambientEval x (deletion U C p) * monomial x C) := by ring
    _ = _ := by rw [h]

theorem local_eval {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (ell p : Coeff I) (x : I → Bool) :
    ambientEval x (localOp U ell p) =
      (∑ C ∈ U.powerset, ell C * monomial x C) * ambientEval x (selector U p) := by
  classical
  unfold localOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C hC
  rw [deletion_eval_mul x U C (Finset.mem_powerset.mp hC)]
  ring

theorem local_operator_norm {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (ell p : Coeff I) (c M : ℝ) (hc : 0 ≤ c)
    (hp : Bounded p M)
    (hell : ∀ x : I → Bool, |∑ C ∈ U.powerset, ell C * monomial x C| ≤ c) :
    Bounded (localOp U ell p) (c*M) := by
  intro x
  rw [local_eval, abs_mul]
  exact mul_le_mul (hell x) (selector_bound U p M hp x) (abs_nonneg _) hc

theorem local_operator_degree {I : Type*} [Fintype I] [DecidableEq I]
    (U : Finset I) (ell p : Coeff I) (h : ℕ) (hp : Degree p h) :
    Degree (localOp U ell p) h := by
  classical
  intro T hT
  unfold localOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro C _
  change ell C * (∑ S : Finset I, if U ⊆ S ∧ S \ C = T then p S else 0) = 0
  have hz : (∑ S : Finset I, if U ⊆ S ∧ S \ C = T then p S else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    split_ifs with hs
    · have hle : T.card ≤ S.card := by
        rw [← hs.2]
        exact Finset.card_le_card Finset.sdiff_subset
      exact hp S (lt_of_lt_of_le hT hle)
    · rfl
  rw [hz, mul_zero]

theorem deletion_comp_eval {I : Type*} [Fintype I] [DecidableEq I]
    (U C V D : Finset I) (p : Coeff I) (T : Finset I) :
    deletion U C (deletion V D p) T =
      ∑ S : Finset I, if (V ⊆ S ∧ U ⊆ S \ D) ∧ (S \ D) \ C = T then p S else 0 := by
  classical
  change (∑ W : Finset I, if U ⊆ W ∧ W \ C = T then
    (∑ S : Finset I, if V ⊆ S ∧ S \ D = W then p S else 0) else 0) = _
  have hdist (W : Finset I) :
      (if U ⊆ W ∧ W \ C = T then
        (∑ S : Finset I, if V ⊆ S ∧ S \ D = W then p S else 0) else 0) =
      ∑ S : Finset I, if U ⊆ W ∧ W \ C = T then
        (if V ⊆ S ∧ S \ D = W then p S else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [hdist]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hV : V ⊆ S
  · rw [Finset.sum_eq_single (S \ D)]
    · by_cases hU : U ⊆ S \ D ∧ (S \ D) \ C = T <;> simp [hV,hU, and_assoc]
    · intro W _ hW
      have he : S \ D ≠ W := Ne.symm hW
      simp [he]
    · simp
  · simp [hV]

theorem deletion_commute_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    (U C V D : Finset I) (hUV : Disjoint U V) (hCU : C ⊆ U) (hDV : D ⊆ V)
    (p : Coeff I) :
    deletion U C (deletion V D p) = deletion V D (deletion U C p) := by
  classical
  funext T
  rw [deletion_comp_eval, deletion_comp_eval]
  apply Finset.sum_congr rfl
  intro S _
  have hUD : Disjoint U D := hUV.mono_right hDV
  have hVC : Disjoint V C := hUV.symm.mono_right hCU
  have h1 : U ⊆ S \ D ↔ U ⊆ S := by
    constructor
    · exact fun h => h.trans Finset.sdiff_subset
    · intro h i hi
      exact Finset.mem_sdiff.mpr ⟨h hi,fun hd => Finset.disjoint_left.mp hUD hi hd⟩
  have h2 : V ⊆ S \ C ↔ V ⊆ S := by
    constructor
    · exact fun h => h.trans Finset.sdiff_subset
    · intro h i hi
      exact Finset.mem_sdiff.mpr ⟨h hi,fun hc => Finset.disjoint_left.mp hVC hi hc⟩
  have he : (S \ D) \ C = (S \ C) \ D := by
    ext i
    simp only [Finset.mem_sdiff]
    tauto
  by_cases hu : U ⊆ S <;> by_cases hv : V ⊆ S <;> simp [h1,h2,he,hu,hv]

theorem local_operator_disjoint {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Finset I) (ell k p : Coeff I) (hUV : Disjoint U V) :
    localOp U ell (localOp V k p) = localOp V k (localOp U ell p) := by
  classical
  unfold localOp
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C hC
  apply Finset.sum_congr rfl
  intro D hD
  rw [deletion_commute_disjoint U C V D hUV (Finset.mem_powerset.mp hC)
    (Finset.mem_powerset.mp hD)]
  exact smul_comm (k D) (ell C) _

noncomputable def directValue {I : Type*} [Fintype I] [DecidableEq I]
    (r : Finset I → Finset I) (p : Coeff I) (x : I → Bool) : ℝ :=
  ∑ S : Finset I, p S * monomial x (r S)

theorem monomial_reduce_symbol {I : Type*} [DecidableEq I]
    (r : Finset I → Finset I) (hr : ∀ S, r S ⊆ S) (x : I → Bool) (S : Finset I) :
    monomial x S * monomial x (S \ r S) = monomial x (r S) := by
  have h : monomial x (S \ r S) * monomial x (r S) = monomial x S := by
    exact Finset.prod_sdiff (s₁ := r S) (s₂ := S) (f := fun i => sign (x i)) (hr S)
  rw [← h]
  calc
    (monomial x (S \ r S) * monomial x (r S)) * monomial x (S \ r S) =
      (monomial x (S \ r S) * monomial x (S \ r S)) * monomial x (r S) := by ring
    _ = _ := by rw [monomial_square,one_mul]

theorem direct_operator_identity {I : Type*} [Fintype I] [DecidableEq I]
    (r : Finset I → Finset I) (hr : ∀ S, r S ⊆ S)
    (H : Finset I → (I → Bool) → ℝ)
    (hH : ∀ S x, (∑ U ∈ S.powerset, H U x) = monomial x (S \ r S))
    (p : Coeff I) (x : I → Bool) :
    directValue r p x =
      ∑ U : Finset I, H U x * ambientEval x (selector U p) := by
  classical
  unfold directValue
  change (∑ S : Finset I, p S * monomial x (r S)) =
    ∑ U : Finset I, H U x * (∑ S : Finset I, (if U ⊆ S then p S else 0) * monomial x S)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← monomial_reduce_symbol r hr x S, ← hH S x]
  rw [← mul_assoc, Finset.mul_sum]
  symm
  calc
    (∑ U : Finset I, H U x * ((if U ⊆ S then p S else 0) * monomial x S)) =
      ∑ U : Finset I, if U ⊆ S then H U x * (p S * monomial x S) else 0 := by
        apply Finset.sum_congr rfl
        intro U _
        by_cases hu : U ⊆ S <;> simp [hu]
    _ = ∑ U ∈ (univ : Finset (Finset I)).filter (fun U => U ⊆ S),
          H U x * (p S * monomial x S) := by rw [Finset.sum_filter]
    _ = _ := by
      have he : (univ : Finset (Finset I)).filter (fun U => U ⊆ S) = S.powerset := by
        ext U
        simp
      rw [he]
      apply Finset.sum_congr rfl
      intro U _
      ring

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.local_operator_norm
#print axioms Nightfall.TensorCharacterV21.local_operator_degree
#print axioms Nightfall.TensorCharacterV21.local_operator_disjoint
#print axioms Nightfall.TensorCharacterV21.direct_operator_identity
