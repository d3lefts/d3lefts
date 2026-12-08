import ActualSourceEfronStein
import EfronSteinDegree
import ProductInfluence

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.RowBound
open Nightfall.Observability.ActualSourceEfronStein
open Nightfall.Observability.ActualSourceInfluenceEnergy
open Nightfall.Observability.ActualSourceVarianceEnergy
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Match the resampling and centered-section presentations of the same
quadratic energy; no relation to immediate posterior risk drop is assumed. -/
theorem pinfl_eq_actual_source_energy
    (p : I → A → ℝ) (hp1 : ∀ i, ∑ a,p i a=1)
    (f : (I → A) → ℝ) (j : I) :
    pinfl p f j = sourceInfluence p f j := by
  let m := pavg p j f
  have hfm : (∑ x,prodMass p x*(f x*m x)) = ∑ x,prodMass p x*(m x)^2 := by
    rw [← resample_sum p hp1 j (fun y => f y*m y)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [m,pavg_update]
    rw [factor_b]
    ring
  have hres : sourceInfluence p f j =
      (∑ x,prodMass p x*(f x)^2) - ∑ x,prodMass p x*(m x)^2 := by
    change (∑ x,prodMass p x*(f x-m x)^2) = _
    calc
      _ = ∑ x, (prodMass p x*(f x)^2-2*(prodMass p x*(f x*m x))+
          prodMass p x*(m x)^2) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hfm]
        ring
  have hv := pvar_avg p hp1 j f
  change pvar p f = pvar p m + pinfl p f j at hv
  rw [pvar_eq p hp1 f, pvar_eq p hp1 m] at hv
  have hm : pexp p m = pexp p f := pexp_avg p hp1 j f
  rw [hm] at hv
  linarith

/-- The actual product-law degree budget supplying the initial energy
for every restarted risk-halving stage, with arbitrary zero-mass atoms. -/
theorem actual_product_degree_energy_budget
    (p : I → A → ℝ) (hp0 : ∀ i a,0 ≤ p i a) (hp1 : ∀ i,∑ a,p i a=1)
    (f : (I → A) → ℝ) (d : ℕ) (hd : HasProdDegreeLE f d) :
    (∑ j,pinfl p f j) ≤ (d:ℝ)*pvar p f := by
  classical
  let E := sectorEnergy p f
  have he (S : Finset I) (hS : d < S.card) : E S = 0 := by
    unfold E sectorEnergy
    apply Finset.sum_eq_zero
    intro x _
    have hz : Nightfall.Observability.ActualSourceANOVA.esComp p S f x = 0 :=
      Nightfall.ProductSpace.EfronStein.esDegree_of_prodDegree p f d hd S hS x
    simp [hz]
  have hI (j : I) : pinfl p f j = ∑ S : Finset I, if j ∈ S then E S else 0 := by
    rw [pinfl_eq_actual_source_energy p hp1,original_source_influence_eq_interaction_energy p hp1]
    rfl
  have hV : pvar p f = ∑ S : Finset I, if S=∅ then 0 else E S :=
    actual_source_variance_es_energy p hp1 f
  calc
    _ = ∑ S : Finset I, ∑ j : I, if j ∈ S then E S else 0 := by
      simp_rw [hI]
      exact Finset.sum_comm
    _ = ∑ S : Finset I, (S.card:ℝ)*E S := by
      apply Finset.sum_congr rfl
      intro S _
      simp [Finset.sum_ite]
    _ ≤ _ := by
      rw [hV]
      exact Nightfall.ProductSpace.Posterior.anova_degree_energy_budget E d
        (sector_energy_nonneg p hp0 f) he

end
end Nightfall.GEv6.LatentProjection
