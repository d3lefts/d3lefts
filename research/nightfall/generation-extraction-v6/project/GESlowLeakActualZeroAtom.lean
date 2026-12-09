import GESlowLeakActualPatternAtom

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The zero-reciprocal law is literally a uniform injection, whose
observable partial pattern must have distinct labels. -/
theorem actual_zero_injection_atom (h : Fintype.card I ≤ Fintype.card A)
    (S : Finset I) (a : ↥S → A) [Decidable (Function.Injective a)] :
    ∑ x, injectionMass h x * restrictionIndicator S a x =
      if Function.Injective a then
        ((Fintype.card A).descFactorial S.card : ℝ)⁻¹ else 0 := by
  classical
  unfold injectionMass
  rw [uniform_push_expectation]
  let z : ↥S → A := fun i => embedByCard h i.val
  have hz : Function.Injective z := fun i j e => Subtype.ext ((embedByCard h).injective e)
  have ht (π : Equiv.Perm A) :
      restrictionIndicator S a (fun i => π (embedByCard h i)) =
        if (∀ i, π (z i)=a i) then (1:ℝ) else 0 := by
    unfold restrictionIndicator z
    exact if_congr Iff.rfl rfl rfl
  simp_rw [ht]
  change labelMatchMass a z = _
  rw [label_match_mass]
  have hiff : SameCollisionPattern a z ↔ Function.Injective a := by
    constructor
    · intro hab i j hij
      exact hz ((hab i j).2 hij)
    · intro ha i j
      exact ⟨fun e => congrArg a (hz e),fun e => congrArg z (ha e)⟩
  by_cases hi : Function.Injective a
  · rw [if_pos hi,if_pos (hiff.mpr hi),Finset.card_image_of_injective _ hi]
    simp
  · rw [if_neg hi,if_neg (fun hp => hi (hiff.mp hp))]

end
end Nightfall.GEv6.InjectionLaw
