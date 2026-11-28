import WeightedSpectralRisk
import AdaptiveSpectralRestorationSimulation

set_option maxHeartbeats 8000000
namespace Nightfall.AdaptiveSpectralRestoration
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cylinder_weighted_coeff_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (A : Finset ι) (h : Word ι) (d m : ℕ) (hd : 2 ≤ d)
    (hmcap : m ≤ if d=2 then 4 else 3) (hc : WeightedClean D A d m)
    (a : Coeff ι) (hdeg : degreeLE a d) (hu : unreadCoeffs a A) :
    (∑ x,cylinderMass p A h x*(poly a x-a ∅)^2)
 ≤ (∑ x,cylinderMass p A h x)*riskCap d*(∑ i,influence a i) := by
  classical
  let F : Finset (Finset ι) := univ.erase ∅
  have hn (S : Finset ι) (hS : S ∈ active a F) : S.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase (active_subset a F hS))
  have hb := cylinder_weighted_spectral_loss D p hp0 hp A h d m hd hmcap hc
    (active a F) (active_support a A d hdeg hu F) hn a
  simp only [active_sum] at hb
  rw [total_influence]
  have hmass : 0 ≤ ∑ x,cylinderMass p A h x := by
    apply Finset.sum_nonneg
    intro x _
    unfold cylinderMass
    split_ifs <;> simp [hp0 x]
  apply (show _ ≤ (∑ x,cylinderMass p A h x)*riskCap d*
      (∑ S ∈ active a F,(S.card:ℝ)*(a S)^2) from by simpa only [F,poly_centered] using hb).trans
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.subset_univ _
    · intro S _ _
      positivity
  · exact mul_nonneg hmass (riskCap_nonneg d)

theorem cylinder_weighted_raw_loss (D : Submodule K (Word ι)) (p : Word ι → ℝ)
    (hp0 : ∀ x,0 ≤ p x) (hp : invariantMass (annihilator D) p)
    (a : Coeff ι) (d m : ℕ) (hd : 2 ≤ d)
    (hmcap : m ≤ if d=2 then 4 else 3) (hdeg : degreeLE a d) (h : History ι)
    (hc : WeightedClean D h.1 d m) :
    (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2)
 ≤ (∑ x,cylinderMass p h.1 h.2 x)*riskCap d*historyPhi a h := by
  classical
  have hl := cylinder_weighted_coeff_loss D p hp0 hp h.1 h.2 d m hd hmcap hc
    (historyCoeff a h) (restrict_degree a h.1 h.2 d hdeg) (restrict_unread a h.1 h.2)
  have he : (∑ x,cylinderMass p h.1 h.2 x*(poly a x-historyOutput a h)^2) =
      ∑ x,cylinderMass p h.1 h.2 x*(poly (historyCoeff a h) x-historyCoeff a h ∅)^2 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : ∀ j ∈ h.1,x j=h.2 j
    · simp only [historyOutput,historyCoeff,restrict_poly,fixRead_of_match _ _ _ hh]
    · simp [cylinderMass,hh]
  rw [he]
  exact hl

#print axioms cylinder_weighted_coeff_loss
#print axioms cylinder_weighted_raw_loss
end Nightfall.AdaptiveSpectralRestoration
