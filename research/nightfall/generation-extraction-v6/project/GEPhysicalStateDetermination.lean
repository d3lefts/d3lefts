import GEMissingDensityPair
import GECharacterClassCount
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Nightfall.GEv6.HermitianWeyl
open Finset Classical
open scoped ComplexOrder
open Nightfall.GEv6.LocalMove Nightfall.GEv6.WeylRank Nightfall.GEv6.ActualLocalSpan
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

/-- Equality of all actual local expectations separates trace-one positive
states precisely at full direct observable rank. -/
theorem physical_state_determination_iff (k : ℕ) :
    (∀ ρ σ : Matrix C C ℂ, ρ.PosSemidef → σ.PosSemidef → ρ.trace = 1 → σ.trace = 1 →
      (∀ B ∈ Submodule.span ℂ (allLocal C k), hs C ρ B = hs C σ B) → ρ = σ) ↔
    Module.finrank ℂ (Submodule.span ℂ (allLocal C k)) = Fintype.card C ^ 2 := by
  classical
  constructor
  · intro h
    have hall (a : Index C) : a ∈ adm C k := by
      by_contra ha
      obtain ⟨ρ,σ,hρ,hσ,trρ,trσ,hne,he⟩ := missing_local_density_pair C k a ha
      exact hne (h ρ σ hρ hσ trρ trσ he)
    let e : {a // Admissible C k a} ≃ Index C :=
      { toFun := Subtype.val
        invFun := fun a => ⟨a, (mem_filter.mp (hall a)).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hd : Fintype.card (Module.Dual (ZMod 2) C) = Fintype.card C := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) C),
        Module.card_eq_pow_finrank (K := ZMod 2) (V := C),
        Nightfall.GEv6.CharacterClassCount.dual_dimension]
    rw [actual_local_rank, Fintype.card_congr e]
    change Fintype.card (C × Module.Dual (ZMod 2) C) = _
    rw [Fintype.card_prod, hd, pow_two]
  · intro hr ρ σ _ _ _ _ he
    have htop : Submodule.span ℂ (allLocal C k) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hr, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]
    ext i j
    let E : Matrix C C ℂ := fun p q => if p = i ∧ q = j then 1 else 0
    have hE := he E (by rw [htop]; trivial)
    have heval (A : Matrix C C ℂ) : hs C A E = star (A i j) := by
      unfold hs E
      simp [ite_and, mul_ite]
    rw [heval,heval] at hE
    simpa using congrArg star hE
end
end Nightfall.GEv6.HermitianWeyl
