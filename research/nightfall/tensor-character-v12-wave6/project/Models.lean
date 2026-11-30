import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

namespace Nightfall.TensorCharacterV12.Wave6
open Finset
abbrev Coeff (I : Type*) := Finset I → ℝ

def Primitive {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (S : Finset I) : Prop :=
  ∀ C : Finset I, C ⊆ S → C.Nonempty → (∑ i ∈ C, f i) ≠ 0

noncomputable instance primitiveDecidable {I G : Type*} [DecidableEq I]
    [AddCommGroup G] (f : I → G) : DecidablePred (Primitive f) := Classical.decPred _

def Degree {I : Type*} (p : Coeff I) (h : ℕ) : Prop :=
  ∀ S, h < S.card → p S = 0

def PrimitiveCoeffs {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) (p : Coeff I) : Prop :=
  ∀ S, ¬ Primitive f S → p S = 0

noncomputable def project {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (f : I → G) : Coeff I →ₗ[ℝ] Coeff I where
  toFun p S := if Primitive f S then p S else 0
  map_add' p q := by
    funext S
    change (if Primitive f S then p S+q S else 0) =
      (if Primitive f S then p S else 0) + (if Primitive f S then q S else 0)
    split_ifs <;> simp
  map_smul' a p := by
    funext S
    change (if Primitive f S then a*p S else 0) =
      a*(if Primitive f S then p S else 0)
    split_ifs <;> simp

noncomputable def codeEval {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] (f : I → G) (chi : G → ℝ) : Coeff I →ₗ[ℝ] ℝ where
  toFun p := ∑ S : Finset I, p S * chi (∑ i ∈ S, f i)
  map_add' p q := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def ambientEval {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → Bool) : Coeff I →ₗ[ℝ] ℝ where
  toFun p := ∑ S : Finset I, p S * ∏ i ∈ S, sign (x i)
  map_add' p q := by simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring

def Bounded {I : Type*} [Fintype I] [DecidableEq I] (p : Coeff I) (M : ℝ) : Prop :=
  ∀ x : I → Bool, |ambientEval x p| ≤ M

noncomputable def deletion {I : Type*} [Fintype I] [DecidableEq I]
    (U C : Finset I) : Coeff I →ₗ[ℝ] Coeff I where
  toFun p S := ∑ V : Finset I, if U ⊆ V ∧ V \ C = S then p V else 0
  map_add' p q := by
    funext S
    change (∑ V : Finset I, if U ⊆ V ∧ V \ C = S then p V+q V else 0) =
      (∑ V : Finset I, if U ⊆ V ∧ V \ C = S then p V else 0) +
      (∑ V : Finset I, if U ⊆ V ∧ V \ C = S then q V else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro V _
    split_ifs <;> simp
  map_smul' a p := by
    funext S
    change (∑ V : Finset I, if U ⊆ V ∧ V \ C = S then a*p V else 0) =
      a*(∑ V : Finset I, if U ⊆ V ∧ V \ C = S then p V else 0)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V _
    split_ifs <;> simp

noncomputable def remainder {I T : Type*} [Fintype I] [DecidableEq I]
    (A : Finset T) (U C : T → Finset I) (w : T → ℝ) : Coeff I →ₗ[ℝ] Coeff I :=
  ∑ t ∈ A, w t • deletion (U t) (C t)

noncomputable def extension {I : Type*}
    (Pi : Coeff I →ₗ[ℝ] Coeff I) (R : ℕ → Coeff I →ₗ[ℝ] Coeff I) :
    ℕ → Coeff I →ₗ[ℝ] Coeff I
  | 0 => LinearMap.id
  | 1 => LinearMap.id
  | 2 => LinearMap.id
  | n+3 => Pi + (extension Pi R n).comp (R (n+3))

noncomputable def W (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n+3 => 1+B (n+3)+B (n+3)*W B n

end Nightfall.TensorCharacterV12.Wave6
