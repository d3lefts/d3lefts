import GESlowLeakUniformPushExpectation
import GESlowLeakRelabelPatternMass
import GESlowLeakRestrictedKeyCount

namespace Nightfall.GEv6.InjectionLaw
open Finset
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Indicator for the literal observed restriction of the output. -/
def restrictionIndicator (S : Finset I) (a : ↥S → A) (x : I → A) : ℝ := by
  classical
  exact if ∀ i : ↥S, x i.val=a i then 1 else 0

theorem actual_positive_key_atom (h : Fintype.card I ≤ Fintype.card A)
    (r : ℕ) (hr : 0 < r) (S : Finset I) (a : ↥S → A) :
    ∑ x, keyRelabelMass h r x * restrictionIndicator S a x =
      (((r.descFactorial ((univ : Finset ↥S).image a).card) *
        r ^ (Fintype.card I - S.card) : ℕ) : ℝ) *
        ((Fintype.card A).descFactorial ((univ : Finset ↥S).image a).card : ℝ)⁻¹ /
        (r : ℝ)^Fintype.card I := by
  classical
  rw [key_relabel_expectation h r hr]
  let c := ((Fintype.card A).descFactorial ((univ : Finset ↥S).image a).card : ℝ)⁻¹
  have hn (k : I → Fin r) :
      (∑ π : Equiv.Perm A, restrictionIndicator S a (sourcedLabel h k π)) /
        (Fintype.card (Equiv.Perm A) : ℝ) =
      if compatibleRestrictedKeys S a k then c else 0 := by
    let z (i : ↥S) := sourcedLabel h k (Equiv.refl A) i.val
    have hterm (π : Equiv.Perm A) :
        restrictionIndicator S a (sourcedLabel h k π) =
          if (∀ i, π (z i)=a i) then (1:ℝ) else 0 := by
      unfold restrictionIndicator
      apply if_congr _ rfl rfl
      simp only [z,sourcedLabel,Equiv.refl_apply]
    simp_rw [hterm]
    change labelMatchMass a z = _
    rw [label_match_mass]
    apply if_congr _ rfl rfl
    unfold compatibleRestrictedKeys SameCollisionPattern
    simp only [z,sourced_label_eq_iff]
  simp_rw [hn]
  have hsum :
      (∑ k : I → Fin r, if compatibleRestrictedKeys S a k then c else 0) =
        (Fintype.card {k : I → Fin r // compatibleRestrictedKeys S a k} : ℝ) * c := by
    classical
    rw [← Finset.sum_filter]
    rw [Finset.sum_const,nsmul_eq_mul]
    congr 1
    exact_mod_cast (Fintype.card_subtype (compatibleRestrictedKeys S a)).symm
  rw [hsum,compatible_restricted_key_count]
  simp [c]

end
end Nightfall.GEv6.InjectionLaw
