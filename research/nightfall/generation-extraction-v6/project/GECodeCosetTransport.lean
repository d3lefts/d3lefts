import GEActualCodeMixture

namespace Nightfall.GEv6.Mix
open Finset Classical
open Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

def codeEval (x : C) : AddChar (Module.Dual (ZMod 2) C) ℂ where
  toFun := fun l => sgn (l x)
  map_zero_eq_one' := by simp [sgn]
  map_add_eq_mul' := fun l m => sgn_add (l x) (m x)

theorem code_eval_bijective : Function.Bijective (codeEval C) := by
  apply Fintype.bijective_iff_injective_and_card.mpr
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    exact sgn_inj (congrArg (fun χ : AddChar (Module.Dual (ZMod 2) C) ℂ => χ (WeylRank.ell C i)) h)
  · rw [AddChar.card_eq,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) C),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := C),
      CharacterClassCount.dual_dimension]

def codeCharacterEquiv := Equiv.ofBijective (codeEval C) (code_eval_bijective C)

theorem translated_code_coordinate (σ : Fin n → ℝ) (x : C) (i : Fin n) :
    coord (WeylRank.ell C) σ (codeEval C x) i = σ i * (sgn (x.val i)).re := rfl

theorem uniform_code_average (f : AddChar (Module.Dual (ZMod 2) C) ℂ → ℝ) :
    (∑ x : C, f (codeEval C x)) / Fintype.card C =
    (∑ χ, f χ) / Fintype.card (AddChar (Module.Dual (ZMod 2) C) ℂ) := by
  have he := (codeCharacterEquiv C).sum_comp f
  have hc := Fintype.card_congr (codeCharacterEquiv C)
  rw [hc]
  exact congrArg (fun t : ℝ => t / _) he

end
end Nightfall.GEv6.Mix
