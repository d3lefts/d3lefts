import ExecutableCatalogue

open scoped BigOperators
open NumberField Module
namespace Nightfall.Flagship
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem presentationRoots_card (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0) :
    (presentationRoots pb c).card = NumberField.Units.torsionOrder K := by
  let q := NumberField.Units.torsionOrder K
  have ht (u : Kˣ) : u ∈ presentationUnits pb c ↔ u ∈ rootsOfUnity q K := by
    rw [mem_presentationUnits pb c hc u, mem_rootsOfUnity]
    constructor
    · intro hu
      apply Units.ext
      exact Nightfall.PoweredClosure.numberField_torsion_annihilates (u : K)
        ((Units.coeHom K).isOfFinOrder hu)
    · intro hu
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨q, NumberField.Units.torsionOrder_pos K,hu⟩
  let e : (presentationUnits pb c) ≃ rootsOfUnity q K :=
    { toFun := fun u => ⟨u.val,(ht u.val).mp u.property⟩
      invFun := fun u => ⟨u.val,(ht u.val).mpr u.property⟩
      left_inv := by intro u; rfl
      right_inv := by intro u; rfl }
  obtain ⟨ζ,hζ⟩ := Nightfall.PoweredClosure.numberField_exists_order_torsion K
  have hp : IsPrimitiveRoot ζ q := by
    change IsPrimitiveRoot ζ (NumberField.Units.torsionOrder K)
    rw [← hζ]
    exact IsPrimitiveRoot.orderOf ζ
  letI : NeZero q := ⟨NumberField.Units.torsionOrder_ne_zero K⟩
  have he : (presentationUnits pb c).card = Nat.card (rootsOfUnity q K) := by
    simpa using Nat.card_congr e
  simpa [presentationRoots] using he.trans hp.card_rootsOfUnity

#print axioms presentationRoots_card
end Nightfall.Flagship
