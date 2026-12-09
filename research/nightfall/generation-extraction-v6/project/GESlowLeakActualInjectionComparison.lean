import GESlowLeakActualReciprocalZero
import GESlowLeakActualIIDNode

namespace Nightfall.GEv6.InjectionLaw
open Finset Polynomial Nightfall.LocalMomentRisk Nightfall.ProductSpace.RowBound
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Transfer for the two actual distributions. The only remaining
import is the scalar reciprocal-grid interpolation inequality. -/
theorem actual_injection_iid_test_comparison (h : Fintype.card I ≤ Fintype.card A)
    (ha : 0 < Fintype.card A) (k : ℕ)
    (grid : ∀ P : Polynomial ℝ, P.natDegree ≤ k-1 →
      (0 ≤ P.eval 0 ∧ P.eval 0 ≤ 1) →
      (∀ r : ℕ, 0 < r → (0 ≤ P.eval ((r:ℝ)⁻¹) ∧ P.eval ((r:ℝ)⁻¹) ≤ 1)) →
      |P.eval ((Fintype.card A:ℝ)⁻¹)-P.eval 0| ≤
        Real.pi^2*((k-1:ℕ):ℝ)^3/(6*(Fintype.card A:ℝ)))
    (g : (I → A) → ℝ) (hg : HasProdDegreeLE g k) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |expectation (fun (_ : I → A) => ((Fintype.card A : ℝ)^Fintype.card I)⁻¹) g -
      expectation (injectionMass h) g| ≤
        Real.pi^2*((k-1:ℕ):ℝ)^3/(6*(Fintype.card A:ℝ)) := by
  have he : keyRelabelMass h (Fintype.card A) =
      (fun (_ : I → A) => ((Fintype.card A : ℝ)^Fintype.card I)⁻¹) :=
    funext (actual_key_alphabet_size_is_iid h ha)
  rw [← he]
  exact injection_expectation_gap_of_grid (keyRelabelMass h) (injectionMass h)
    (fun r => (key_relabel_mass_total h r).1) (fun r => (key_relabel_mass_total h r).2)
    (injection_mass_total h).1 (injection_mass_total h).2
    (actual_key_reciprocal_moment h) (actual_injection_reciprocal_zero h)
    k _ ha grid g hg hb

end
end Nightfall.GEv6.InjectionLaw
