import GELatentProjectionActualStaged

namespace Nightfall.GEv6.LatentProjection
open Finset Nightfall.Route1Polylog
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Mixture
noncomputable section

theorem stagedDepth_mono_info (d N : ℕ) (hd : 0 < d) {J J' : ℝ} (hle : J ≤ J') :
    stagedDepth d J N ≤ stagedDepth d J' N := by
  unfold stagedDepth
  refine Finset.sum_le_sum fun j _ => Nat.ceil_mono ?_
  have h := stage_radius_positive j
  have ha := stage_information_rate_positive hd
  exact max_le_max_left 1 (max_le_max_left _ (div_le_div_of_nonneg_right hle (by positivity)))

/-- The finite-mixture certificate applies to the original source law.
The information budget may be arbitrarily close to the Wyner infimum;
no attainment assumption and no latent query is used. -/
theorem actual_staged_tree_wyner {I A : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (ν : (I → A) → ℝ) (hne : (wynerSet ν).Nonempty)
    (f : (I → A) → ℝ) (hb : ∀ x,0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (hd : 0 < d) (hg : HasProdDegreeLE f d)
    (J : ℝ) (hJ : wynerCI ν < J) (N : ℕ) :
    ∃ t : DTree I A, (∀ x,t.queries x ≤ stagedDepth d J N) ∧
      (∑ x,ν x*(f x-t.eval x)^2) ≤ stageRadius N := by
  obtain ⟨J0, ⟨k,w,Q,hw0,hw1,hQ0,hQ1,hν,rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne hJ
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp at hw1
    · exact hp
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let s : BayesStage I A (Fin k) d := ⟨∅,w,f,hw0,by simp,hb,hg⟩
  have hV : Vs s.weight = 1 := hw1
  obtain ⟨t,ht,hr⟩ := actual_staged_tree_dyadic Q hQ0 hQ1 hd s hV N
  have heq : stageJ Q s = mutInfo Q w := info_empty Q w
  refine ⟨t,fun x => (ht x).trans (stagedDepth_mono_info d N hd (show stageJ Q s ≤ J by rw [heq]; exact hlt.le)),?_⟩
  have hEx : Ex Q w (fun x => (f x-t.eval x)^2) = ∑ x,ν x*(f x-t.eval x)^2 := by
    unfold Ex pexp
    simp only [hν,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun θ _ => by ring
  rw [← hEx]
  exact hr

end
end Nightfall.GEv6.LatentProjection
