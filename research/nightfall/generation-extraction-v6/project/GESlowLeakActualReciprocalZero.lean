import GESlowLeakActualReciprocalMoments
import GESlowLeakActualZeroAtom

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
open Nightfall.Route1ReciprocalAtom
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem actual_injection_reciprocal_zero (h : Fintype.card I ≤ Fintype.card A)
    (S : Finset I) (a : I → A) :
    (injectionAtomPoly S a).eval 0 = expectation (injectionMass h) (indMono S a) := by
  classical
  by_cases hS : S = ∅
  · subst S
    simp only [injectionAtomPoly,if_pos rfl,Polynomial.eval_one,expectation,indMono,
      Finset.prod_empty,mul_one]
    exact (injection_mass_total h).2.symm
  let aS : ↥S → A := fun i => a i.val
  have hiff : S.card = (S.image a).card ↔ Function.Injective aS := by
    rw [eq_comm,Finset.card_image_iff]
    constructor
    · intro hh i j e
      exact Subtype.ext (hh i.property j.property e)
    · intro hh i hi j hj e
      exact congrArg Subtype.val (hh (show aS ⟨i,hi⟩ = aS ⟨j,hj⟩ from e))
  unfold expectation
  simp_rw [← restriction_indicator_eq_monomial S a]
  rw [actual_zero_injection_atom h S aS,injectionAtomPoly,if_neg hS,
    Polynomial.eval_mul,Polynomial.eval_C,reciprocalAtom_eval_zero _ _ Finset.card_image_le,
    ← cast_desc_factorial_real]
  by_cases he : S.card=(S.image a).card
  · rw [if_pos he,if_pos (hiff.mp he),← he,mul_one]
  · rw [if_neg he,if_neg (fun hi => he (hiff.mpr hi)),mul_zero]

end
end Nightfall.GEv6.InjectionLaw
