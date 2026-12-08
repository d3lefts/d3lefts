import GELatentProjectionActualDichotomy
import Route1WynerSimulation

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

/-- In a posterior represented with common frozen rows on read sites, the
energy/information dichotomy produces a legally unread original coordinate.
This prevents the adaptive schedule from silently charging a repeat read. -/
theorem unread_actual_posterior_energy_or_information
    (P : T → I → A → ℝ) (hP0 : ∀ θ i a, 0 ≤ P θ i a)
    (hP1 : ∀ θ i, ∑ a, P θ i a=1)
    (π : T → ℝ) (hp : ∀ θ, 0 ≤ π θ) (hp1 : ∑ θ,π θ=1)
    (g : (I → A) → ℝ) (d : ℕ) (hd : 0 < d)
    (hg : HasProdDegreeLE g d) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (B : Finset I) (hInv : ∀ j ∈ B, Inv g j)
    (r : I → A → ℝ) (hFrozen : ∀ j ∈ B, ∀ θ, P θ j = r j)
    (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1)
    (hvdef : v = ∑ θ,π θ*pexp (P θ)
      (fun x => (g x - ∑ η,π η*pexp (P η) g)^2)) :
    ∃ j : I, j ∉ B ∧ (
      Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) ≤
        (∑ θ,π θ*pinfl (P θ) g j) ∨
      v^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2) <
        ∑ θ,π θ*kl (P θ j) (qmix P π j)) := by
  obtain ⟨j,hj⟩ := actual_posterior_energy_or_information P hP0 hP1 π hp hp1
    g d hd hg hb v hv hv1 hvdef
  refine ⟨j,?_,hj⟩
  intro hB
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rcases hj with h | h
  · have hz : (∑ θ,π θ*pinfl (P θ) g j) = 0 := by
      simp only [pinfl_inv _ _ _ (hInv j hB),mul_zero,Finset.sum_const_zero]
    have ha : 0 < Real.sqrt (3*(v/2)^5/(12500*(Real.pi^2*(d:ℝ)^2)^6)) :=
      Real.sqrt_pos.2 (by positivity)
    linarith
  · have hq : qmix P π j = r j := by
      funext b
      unfold qmix Vs
      simp only [hFrozen j hB, ← Finset.sum_mul, hp1, one_mul, div_one]
    have hz : (∑ θ,π θ*kl (P θ j) (qmix P π j)) = 0 := by
      simp [hq,hFrozen j hB,kl]
    have ha : 0 < v^3/(93312*(Real.pi^2*(d:ℝ)^2)*((d:ℝ)^2)^2) := by positivity
    linarith

end
end Nightfall.GEv6.LatentProjection
