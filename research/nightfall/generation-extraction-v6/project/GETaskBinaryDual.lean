import GETaskIntrinsicCurve

namespace Nightfall.GEv6.TaskPricing
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

def charBinaryBit (s : AddChar V ℂ) (x : V) : ZMod 2 := by
  classical
  exact if s x = 1 then 0 else 1

def binaryDualOfChar (s : AddChar V ℂ) : V →ₗ[ZMod 2] ZMod 2 where
  toFun := charBinaryBit s
  map_add' x y := by
    classical
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases char_sign char_two_task_add s x with hx | hx <;>
      rcases char_sign char_two_task_add s y with hy | hy <;>
      simp [charBinaryBit, s.map_add_eq_mul, hx, hy, h11]
  map_smul' a x := by
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a <;> decide
    rcases ha with ha | ha <;> subst a <;> simp [charBinaryBit]

def signOfBinary (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else -1

theorem signOfBinary_add (a b : ZMod 2) :
    signOfBinary (a+b) = signOfBinary a * signOfBinary b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha,hb,signOfBinary,h11]

def binaryDualCharacter (f : V →ₗ[ZMod 2] ZMod 2) : AddChar V ℂ :=
  ⟨fun x => signOfBinary (f x), by simp [signOfBinary],
    fun x y => by rw [map_add, signOfBinary_add]⟩

/-- The uniform binary-linear secret and the uniform ambient complex
character are the same finite sample space, with exactly the same oracle. -/
def binaryDualCharacterEquiv : (V →ₗ[ZMod 2] ZMod 2) ≃ AddChar V ℂ where
  toFun := binaryDualCharacter
  invFun := binaryDualOfChar
  left_inv f := by
    ext x
    change charBinaryBit (binaryDualCharacter f) x = f x
    have hb : f x = 0 ∨ f x = 1 := by
      generalize f x = b
      fin_cases b <;> decide
    rcases hb with hb | hb <;> simp [charBinaryBit,binaryDualCharacter,signOfBinary,hb]
  right_inv s := by
    ext x
    change signOfBinary (charBinaryBit s x) = s x
    rcases char_sign char_two_task_add s x with hx | hx <;> simp [signOfBinary,charBinaryBit,hx]

theorem binaryDualChar_phase (f : V →ₗ[ZMod 2] ZMod 2) (x : V) :
    sign (binaryDualCharacterEquiv f) x = (if f x=0 then 1 else -1 : ℝ) := by
  change Complex.re (signOfBinary (f x)) = _
  by_cases h : f x=0 <;> simp [signOfBinary,h]

end
end Nightfall.GEv6.TaskPricing
