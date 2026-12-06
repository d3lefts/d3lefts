import GECodeCosetTransport
import GEParallelOptimum
import GEUnreadPosterior

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.LocalMove Nightfall.GEv6.ParallelOptimum
open Nightfall.GEv6.CharacterMarginals Nightfall.StructuralInformation.T2UniformParseval
open Classical
noncomputable section
variable {n : ℕ} [Nonempty (Fin n)]

private theorem z2_cases_58 : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide

/-- Word encoding used by the existing two-stage simulator. -/
def actualBoolWord (x : Word n) : Fin n → Bool := fun i => decide (x i = 0)

def actualBoolWordEmbedding : Word n ↪ (Fin n → Bool) :=
  ⟨actualBoolWord,by
    intro x y h
    funext i
    have hi := congrFun h i
    rcases z2_cases_58 (x i) with hx | hx <;>
      rcases z2_cases_58 (y i) with hy | hy <;>
      simp_all [actualBoolWord]⟩

def actualTranslation (x : Word n) : Fin n → ℝ := fun i => (sgn (x i)).re

theorem actual_translation_squared (x : Word n) (i : Fin n) :
    actualTranslation x i * actualTranslation x i = 1 := by
  rcases z2_cases_58 (x i) with h | h <;> simp [actualTranslation,sgn,h]

theorem actual_translated_word (C : Submodule (ZMod 2) (Word n))
    (x : Word n) (c : C) :
    Xfull (WeylRank.ell C) (actualTranslation x) (codeEval C c) =
      actualBoolWord (x+c.val) := by
  funext i
  change decide (coord (WeylRank.ell C) (actualTranslation x) (codeEval C c) i = 1) =
    decide ((x+c.val) i=0)
  rw [translated_code_coordinate C]
  rcases z2_cases_58 (x i) with hx | hx <;>
    rcases z2_cases_58 (c.val i) with hc | hc <;>
    simp [actualTranslation,sgn,hx,hc,one_add_one_z2] <;> norm_num

def actualCosetEmbedding : Finset (Word n) ↪ Finset (Fin n → Bool) :=
  ⟨Finset.map actualBoolWordEmbedding,Finset.map_injective _⟩

theorem actual_code_coset_eq (C : Submodule (ZMod 2) (Word n)) (x : Word n) :
    cosetOf (WeylRank.ell C) (actualTranslation x) =
      actualCosetEmbedding (cosetSet C x) := by
  classical
  ext y
  change y ∈ univ.image (Xfull (WeylRank.ell C) (actualTranslation x)) ↔
    y ∈ (cosetSet C x).map actualBoolWordEmbedding
  constructor
  · intro h
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨c,rfl⟩ := (code_eval_bijective C).2 s
    rw [actual_translated_word C x c]
    apply Finset.mem_map.mpr
    exact ⟨x+c.val,by simpa [cosetSet] using c.property,rfl⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    have hw' : w-x∈C := by simpa [cosetSet] using hw
    let c : C := ⟨w-x,hw'⟩
    refine Finset.mem_image.mpr ⟨codeEval C c,Finset.mem_univ _,?_⟩
    rw [actual_translated_word C x c]
    change actualBoolWord (x+(w-x)) = actualBoolWord w
    congr 1
    abel

theorem actual_code_coset_law (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ) :
    cosetLaw (WeylRank.ell C) p actualTranslation =
      sliceMass actualCosetEmbedding (sliceMass (cosetSet C) p) := by
  classical
  funext K
  have h := Extraction.sum_sliceMass_mul (cosetSet C) p
    (fun S => if actualCosetEmbedding S = K then (1 : ℝ) else 0)
  unfold cosetLaw sliceMass at *
  simpa only [actual_code_coset_eq,mul_ite,mul_one,mul_zero] using h.symm

theorem actual_code_budget_le (C : Submodule (ZMod 2) (Word n)) (S : Finset (Fin n))
    (p : Word n → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x,p x=1) :
    Hm (fun z => ∑ x, nuX (WeylRank.ell C) S p actualTranslation x z) / Real.log 2 ≤
      entropy (sliceMass (cosetSet C) p) / Real.log 2 := by
  have h := budget_le_coset (WeylRank.ell C) S p hp hp1 actualTranslation
    actual_translation_squared
  rw [actual_code_coset_law C p] at h
  rw [entropy_of_injective_support actualCosetEmbedding _
      (fun _ _ _ _ he => actualCosetEmbedding.injective he)] at h
  exact h

end
end Nightfall.GEv6.Mix
