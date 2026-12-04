import GERobustCharacterShadow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Realize the actual task restriction (V^* → J^*), preserving the
Fourier tests indexed by the original task subspace (§11.2). -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

private def binaryComplexSign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

private theorem binaryComplexSign_add (x y : ZMod 2) :
    binaryComplexSign (x + y) = binaryComplexSign x * binaryComplexSign y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases x <;> fin_cases y
  · change binaryComplexSign (0+0) = binaryComplexSign 0 * binaryComplexSign 0
    simp [binaryComplexSign]
  · change binaryComplexSign (0+1) = binaryComplexSign 0 * binaryComplexSign 1
    simp [binaryComplexSign]
  · change binaryComplexSign (1+0) = binaryComplexSign 1 * binaryComplexSign 0
    simp [binaryComplexSign]
  · change binaryComplexSign (1+1) = binaryComplexSign 1 * binaryComplexSign 1
    simp [binaryComplexSign, h10, h11]

private theorem double_zero_binary_module {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (x : A) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Frequency indexed by a vector, evaluated on a binary linear functional. -/
def taskEvaluationCharacter (v : V) : AddChar (Module.Dual (ZMod 2) V) ℂ where
  toFun f := binaryComplexSign (f v)
  map_zero_eq_one' := by simp [binaryComplexSign]
  map_add_eq_mul' f g := binaryComplexSign_add (f v) (g v)

theorem task_evaluation_character_injective :
    Function.Injective (taskEvaluationCharacter (V := V)) := by
  intro v w he
  by_contra hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (sub_ne_zero.mpr hne)
  have hfw : f v ≠ f w := by
    intro h
    rw [map_sub, h, sub_self] at hf
    exact zero_ne_one hf
  have hval : binaryComplexSign (f v) = binaryComplexSign (f w) :=
    congrArg (fun s : AddChar (Module.Dual (ZMod 2) V) ℂ => s f) he
  have hsign : Function.Injective binaryComplexSign := by
    intro x y h
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    fin_cases x <;> fin_cases y
    · rfl
    · change binaryComplexSign 0 = binaryComplexSign 1 at h
      norm_num [binaryComplexSign, h10] at h
    · change binaryComplexSign 1 = binaryComplexSign 0 at h
      norm_num [binaryComplexSign, h10] at h
    · rfl
  exact hfw (hsign hval)

private noncomputable def binaryCoordinates (A : Type) [AddCommGroup A] [Module (ZMod 2) A]
    [Module.Finite (ZMod 2) A] : A ≃ (Fin (Module.finrank (ZMod 2) A) → ZMod 2) :=
  (((Module.finBasis (ZMod 2) A).repr).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _)).toEquiv

theorem task_evaluation_character_surjective [Module.Finite (ZMod 2) V]
    [Fintype V] [Fintype (Module.Dual (ZMod 2) V)] :
    Function.Surjective (taskEvaluationCharacter (V := V)) := by
  classical
  have hc (A : Type) [AddCommGroup A] [Module (ZMod 2) A] [Module.Finite (ZMod 2) A]
      [Fintype A] : Fintype.card A = 2 ^ Module.finrank (ZMod 2) A := by
    rw [Fintype.card_congr (binaryCoordinates A), Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have he : Fintype.card (AddChar (Module.Dual (ZMod 2) V) ℂ) = Fintype.card V := by
    rw [AddChar.card_eq, hc (Module.Dual (ZMod 2) V), hc V, Subspace.dual_finrank_eq]
  by_contra hn
  have h := Fintype.card_lt_of_injective_not_surjective _ task_evaluation_character_injective hn
  exact (Nat.ne_of_lt h) he.symm

theorem task_evaluation_character_pullback (J : Submodule (ZMod 2) V) (v : J) :
    pullbackBinaryCharacter J.dualRestrict.toAddMonoidHom (taskEvaluationCharacter v) =
      taskEvaluationCharacter (v : V) := by
  ext f
  rfl

/-- Actual restricted secret on (J^*): every moment used on the right is
tested on the original space at the corresponding vector of (J). -/
theorem robust_task_subspace_entropy [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (J : Submodule (ZMod 2) V) [Fintype J] [Fintype (Module.Dual (ZMod 2) J)]
    [DecidableEq (Module.Dual (ZMod 2) J)]
    (p : Module.Dual (ZMod 2) V → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (η : ℝ) (hη : 0 ≤ η)
    (hm : ∀ v : J, v ≠ 0 → |walshReal p (taskEvaluationCharacter (v : V))| ≤ η) :
    (Module.finrank (ZMod 2) J : ℝ) * Real.log 2 -
      Real.log (1 + ((2 : ℝ)^Module.finrank (ZMod 2) J - 1)*η^2) ≤ entropy p := by
  classical
  let B : Finset (AddChar (Module.Dual (ZMod 2) V) ℂ) :=
    Finset.univ.image (fun v : J => taskEvaluationCharacter (v : V))
  have hzero {A : Type} [AddCommGroup A] [Module (ZMod 2) A] :
      taskEvaluationCharacter (0 : A) = 1 := by
    ext f
    simp [taskEvaluationCharacter, binaryComplexSign]
  have hm' : ∀ s ∈ B, s ≠ 1 → |walshReal p s| ≤ η := by
    intro s hs hn
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    apply hm v
    intro h
    subst v
    exact hn hzero
  have hB : ∀ s : AddChar (Module.Dual (ZMod 2) J) ℂ, s ≠ 1 →
      pullbackBinaryCharacter J.dualRestrict.toAddMonoidHom s ∈ B := by
    intro s _
    obtain ⟨v, rfl⟩ := task_evaluation_character_surjective s
    rw [task_evaluation_character_pullback]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hd := Subspace.dual_finrank_eq (K := ZMod 2) (V := J)
  let e := (binaryCoordinates (Module.Dual (ZMod 2) J)).trans
    (Equiv.piCongrLeft (fun _ : Fin (Module.finrank (ZMod 2) J) => ZMod 2) (finCongr hd))
  exact robust_binary_walsh_restriction_entropy double_zero_binary_module _ e
    J.dualRestrict.toAddMonoidHom (fun y => Subspace.dualRestrict_surjective (W := J) y) p hp h1 B hB η hη hm'

end Nightfall.GEv6
