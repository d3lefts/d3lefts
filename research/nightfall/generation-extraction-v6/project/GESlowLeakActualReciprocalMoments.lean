import GESlowLeakActualPatternAtom
import GESlowLeakInjectionReciprocal

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
open Nightfall.Route1ReciprocalAtom
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem cast_desc_factorial_real (r l : ℕ) :
    (r.descFactorial l : ℝ) = ∏ i ∈ Finset.range l, ((r : ℝ) - (i : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  by_cases h : r < l
  · have hm : r ∈ Finset.range l := Finset.mem_range.mpr h
    rw [Finset.prod_eq_zero hm (by simp),Finset.prod_eq_zero hm (by simp)]
  · apply Finset.prod_congr rfl
    intro i hi
    exact Nat.cast_sub (show i ≤ r by have := Finset.mem_range.mp hi; omega)

theorem restriction_image_card (S : Finset I) (a : I → A) :
    ((univ : Finset ↥S).image (fun i => a i.val)).card = (S.image a).card := by
  congr 1
  ext x
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hh⟩
    exact ⟨⟨i,hi⟩,hh⟩

theorem restriction_indicator_eq_monomial (S : Finset I) (a x : I → A) :
    restrictionIndicator S (fun i => a i.val) x = indMono S a x := by
  classical
  unfold restrictionIndicator indMono
  by_cases h : ∀ i : ↥S, x i.val=a i.val
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one (fun i hi => if_pos (h ⟨i,hi⟩))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    symm
    exact Finset.prod_eq_zero i.property (if_neg hi)

theorem actual_key_reciprocal_moment (h : Fintype.card I ≤ Fintype.card A)
    (r : ℕ) (hr : 0 < r) (S : Finset I) (a : I → A) :
    (injectionAtomPoly S a).eval ((r : ℝ)⁻¹) =
      expectation (keyRelabelMass h r) (indMono S a) := by
  classical
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hS : S = ∅
  · subst S
    simp only [injectionAtomPoly,if_pos rfl,Polynomial.eval_one,expectation,indMono,
      Finset.prod_empty,mul_one]
    exact (key_relabel_mass_total h r).2.symm
  unfold expectation
  simp_rw [← restriction_indicator_eq_monomial S a]
  rw [actual_positive_key_atom h r hr,restriction_image_card S a,
    injectionAtomPoly,if_neg hS,Polynomial.eval_mul,Polynomial.eval_C,
    reciprocalAtom_eval_inv _ _ Finset.card_image_le _ hr']
  rw [← cast_desc_factorial_real,← cast_desc_factorial_real,Nat.cast_mul,Nat.cast_pow]
  have hcard : S.card ≤ Fintype.card I := Finset.card_le_univ S
  have hexp : Fintype.card I = (Fintype.card I - S.card) + S.card := by omega
  conv_rhs => rw [show (r : ℝ)^Fintype.card I =
    (r : ℝ)^(Fintype.card I-S.card)*(r : ℝ)^S.card by rw [← pow_add,← hexp]]
  field_simp [hr']
  <;> ring

end
end Nightfall.GEv6.InjectionLaw
