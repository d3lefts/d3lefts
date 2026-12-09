import GELatentProjectionTolerance

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section
variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype T] [DecidableEq T] [Nonempty T]

/-- The actual fixed product decomposition, not an optimizer over a
different latent, pays its own root information in the printed staged
schedule. The zero-step case uses the root mean. -/
theorem fixed_decomposition_tolerance
    (P : T → I → A → ℝ) (h0 : ∀ θ i a,0 ≤ P θ i a)
    (h1 : ∀ θ i,∑ a,P θ i a=1) (w : T → ℝ)
    (hw : ∀ θ,0 ≤ w θ) (hw1 : ∑ θ,w θ=1)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (hd : 0 < d) (hg : HasProdDegreeLE f d)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ (q : ℕ) (t : DTree I A), (∀ x,t.queries x ≤ q) ∧
      Ex P w (fun x => (f x-t.eval x)^2) ≤ τ ∧
      (if 1/4 ≤ τ then q = 0 else
        ∃ N, stageRadius (N+1) ≤ τ ∧ τ < stageRadius N ∧
          (q:ℝ) ≤ 2*((N:ℝ)+1) +
            energyTolerance d τ/(1-1/(2:ℝ)^((3:ℝ)/2)) +
            informationTolerance d (mutInfo P w) τ/(1-1/(8:ℝ))) := by
  let s : BayesStage I A T d := ⟨∅,w,f,hw,by simp,hb,hg⟩
  have hm : Vs s.weight = 1 := hw1
  have hJ : stageJ P s = mutInfo P w := info_empty P w
  by_cases hτ4 : (1/4:ℝ) ≤ τ
  · obtain ⟨t,hq,hr⟩ := actual_staged_tree_dyadic P h0 h1 hd s hm 0
    have hq' : ∀ x,t.queries x ≤ 0 := by
      intro x
      simpa [stagedDepth] using hq x
    have hr' : Ex P w (fun x => (f x-t.eval x)^2) ≤ 1/4 := by
      simpa [stageRadius,s] using hr
    exact ⟨0,t,hq',hr'.trans hτ4,by rw [if_pos hτ4]⟩
  · obtain ⟨N,hN,hN'⟩ := dyadic_tolerance_bracket τ hτ (lt_of_not_ge hτ4)
    obtain ⟨t,hq,hr⟩ := actual_staged_tree_dyadic P h0 h1 hd s hm (N+1)
    have hJ0 : 0 ≤ stageJ P s := stage_info_nonneg P h0 h1 s
    have ha : 1 < (2:ℝ)^((3:ℝ)/2) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hden : 0 ≤ 1-1/(2:ℝ)^((3:ℝ)/2) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (show 0 < (2:ℝ)^((3:ℝ)/2) by positivity)).mpr
      simpa using ha.le
    refine ⟨stagedDepth d (stageJ P s) (N+1),t,hq,hr.trans hN,?_⟩
    simp only [hτ4,if_false]
    refine ⟨N,hN,hN',?_⟩
    refine (dyadic_depth_budget d N hd _ hJ0).trans ?_
    rw [← hJ]
    exact add_le_add (add_le_add_right (div_le_div_of_nonneg_right
      (dyadic_energy_tolerance d N hd τ hτ hN'.le) hden) _)
      (div_le_div_of_nonneg_right (dyadic_info_tolerance d N hd _ τ hJ0 hτ hN'.le) (by norm_num))

end
end Nightfall.GEv6.LatentProjection
