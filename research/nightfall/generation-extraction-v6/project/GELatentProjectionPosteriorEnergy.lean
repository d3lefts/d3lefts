import GELatentProjectionDegreeEnergy
import GELatentProjectionBayesRisk
import GELatentProjectionSectionEnergy
import Route1WynerSimulation

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype T]

def posteriorEnergy (P : T → I → A → ℝ) (w : T → ℝ) (f : (I → A) → ℝ) :=
  ∑ θ,w θ*(∑ j,pinfl (P θ) f j)

/-- The actual posterior squared-energy budget is charged to the risk
at the start of each stage, not merely to the ambient number of sites. -/
theorem posteriorEnergy_le_degree_risk
    (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
    (h1 : ∀ θ i,∑ a,P θ i a=1)
    (w : T → ℝ) (hw : ∀ θ,0 ≤ w θ) (f : (I → A) → ℝ) (d : ℕ)
    (hd : HasProdDegreeLE f d) :
    posteriorEnergy P w f ≤ (d:ℝ)*mvar P w f := by
  have hv : (∑ θ,w θ*pvar (P θ) f) ≤ mvar P w f := by
    rw [mvar_decomp P h1]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun θ _ => mul_nonneg (hw θ) (sq_nonneg _))
  calc
    _ ≤ ∑ θ,w θ*((d:ℝ)*pvar (P θ) f) := by
      unfold posteriorEnergy
      exact Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
        (actual_product_degree_energy_budget (P θ) (h0 θ) (h1 θ) f d hd) (hw θ)
    _ = (d:ℝ)*∑ θ,w θ*pvar (P θ) f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun θ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem posteriorEnergy_read_delta
    (P : T → I → A → ℝ) (h1 : ∀ θ i,∑ a,P θ i a=1)
    (w : T → ℝ) (f : (I → A) → ℝ) (j : I) :
    (∑ b,posteriorEnergy P (upd P w j b) (sect f j b)) =
      posteriorEnergy P w f - ∑ θ,w θ*pinfl (P θ) f j :=
  bayes_section_energy_drift P h1 w f j

end
end Nightfall.GEv6.LatentProjection
