import Direct
import Mobius
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12.Wave2

noncomputable def symbolMobius {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (U : Finset I) : ℝ :=
  mobius (fun S => symbol p S x) U

theorem symbol_mobius_reconstruct {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) :
    (∑ U ∈ S.powerset, symbolMobius p x U) = symbol p S x :=
  mobius_reconstruct (fun T => symbol p T x) S

noncomputable def canonicalCoeffs {I G : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup G] (p : I → G) (a : Finset I → ℝ) (T : Finset I) : ℝ :=
  ∑ S : Finset I, if reduce p S = T then a S else 0

theorem canonical_coeffs_primitive {I G : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup G] (p : I → G) (a : Finset I → ℝ) (T : Finset I)
    (hT : ¬ Primitive p T) : canonicalCoeffs p a T = 0 := by
  classical
  unfold canonicalCoeffs
  apply Finset.sum_eq_zero
  intro S _
  by_cases h : reduce p S = T
  · exact False.elim (hT (h ▸ reduce_primitive p S))
  · simp [h]

theorem canonical_coeffs_degree {I G : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup G] (p : I → G) (a : Finset I → ℝ) (d : ℕ)
    (ha : ∀ S, d < S.card → a S = 0) (T : Finset I) (hT : d < T.card) :
    canonicalCoeffs p a T = 0 := by
  classical
  unfold canonicalCoeffs
  apply Finset.sum_eq_zero
  intro S _
  by_cases h : reduce p S = T
  · have hs : T.card ≤ S.card := by
      rw [← h]
      exact Finset.card_le_card (reduce_best p S).1.1
    simp [h,ha S (lt_of_lt_of_le hT hs)]
  · simp [h]

theorem canonical_coeffs_code {I G : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup G] (p : I → G) (a : Finset I → ℝ) (chi : G → ℝ) :
    (∑ T : Finset I, canonicalCoeffs p a T * chi (freq p T)) =
      ∑ S : Finset I, a S * chi (freq p S) := by
  classical
  unfold canonicalCoeffs
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single (reduce p S)]
  · simp [(reduce_best p S).1.2]
  · intro T _ hT
    simp [Ne.symm hT]
  · simp

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.symbol_mobius_reconstruct
#print axioms Nightfall.TensorCharacterV21.canonical_coeffs_primitive
#print axioms Nightfall.TensorCharacterV21.canonical_coeffs_degree
#print axioms Nightfall.TensorCharacterV21.canonical_coeffs_code
