import GESlowLeakActualPatternAtom

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- At the alphabet-size reciprocal node the actual output is IID uniform,
pointwise on full configurations, not just on low-order marginals. -/
theorem actual_key_alphabet_size_is_iid (h : Fintype.card I ≤ Fintype.card A)
    (ha : 0 < Fintype.card A) (a : I → A) :
    keyRelabelMass h (Fintype.card A) a =
      ((Fintype.card A : ℝ)^Fintype.card I)⁻¹ := by
  classical
  let S : Finset I := univ
  let b : ↥S → A := fun i => a i.val
  have htest (x : I → A) : restrictionIndicator S b x =
      if x=a then (1:ℝ) else 0 := by
    unfold restrictionIndicator
    apply if_congr _ rfl rfl
    constructor
    · intro hx
      funext i
      exact hx ⟨i,mem_univ i⟩
    · intro hh
      subst x
      intro i
      rfl
  have hexp : (∑ x, keyRelabelMass h (Fintype.card A) x * restrictionIndicator S b x) =
      keyRelabelMass h (Fintype.card A) a := by
    simp_rw [htest]
    rw [sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [← hexp,actual_positive_key_atom h (Fintype.card A) ha S b]
  let l := ((univ : Finset ↥S).image b).card
  have hl : l ≤ Fintype.card A := Finset.card_le_univ _
  have hNZ : ((Fintype.card A).descFactorial l : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hl).ne'
  have hs : S.card = Fintype.card I := by simp [S]
  rw [hs,Nat.sub_self,pow_zero,mul_one,div_eq_mul_inv]
  change ((Fintype.card A).descFactorial l : ℝ) *
    ((Fintype.card A).descFactorial l : ℝ)⁻¹ * _ = _
  rw [mul_inv_cancel₀ hNZ,one_mul]

end
end Nightfall.GEv6.InjectionLaw
