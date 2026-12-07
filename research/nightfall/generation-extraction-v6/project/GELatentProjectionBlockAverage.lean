import Mathlib

namespace Nightfall.GEv6.LatentProjection
open Finset
noncomputable section

/-- Weighted finite Hölder/Jensen in the exact form used to average
over the joint law of a uniform time level and its posterior history. -/
theorem mean_le_rpow_of_moment {J : Type} [Fintype J]
    (w x : J → ℝ) (p B : ℝ) (hw : ∀ j,0 ≤ w j) (hw1 : ∑ j,w j=1)
    (hx : ∀ j,0 ≤ x j) (hp : 1 ≤ p)
    (hB : (∑ j,w j * x j ^ p) ≤ B) :
    (∑ j,w j*x j) ≤ B ^ (1/p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hx0 : 0 ≤ ∑ j,w j*x j := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hx j)
  have h := (Real.convexOn_rpow hp).map_sum_le (t := (Finset.univ : Finset J))
    (fun j _ => hw j) hw1 (fun j _ => (hx j : x j ∈ Set.Ici (0:ℝ)))
  have h' : (∑ j,w j*x j)^p ≤ B := by
    have hh : (∑ j,w j*x j)^p ≤ ∑ j,w j * x j ^ p := by
      simpa only [smul_eq_mul] using h
    exact hh.trans hB
  have h'' := Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) h' (by positivity : 0 ≤ 1/p)
  rw [← Real.rpow_mul hx0, show p*(1/p)=1 by field_simp, Real.rpow_one] at h''
  exact h''

/-- Equation (5.1): the two drift budgets must be combined on the
same joint level-history law, not by applying a pointwise decrease. -/
theorem two_potential_block_average {J : Type} [Fintype J]
    (w v : J → ℝ) (energy : J → Bool) (p A B final : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j,w j=1) (hv : ∀ j,0 ≤ v j)
    (hp : 1 ≤ p) (hfinal : final ≤ ∑ j,w j*v j)
    (hA : (∑ j,w j * (if energy j then v j else 0)^p) ≤ A)
    (hB : (∑ j,w j * (if energy j then 0 else v j)^((3:ℝ))) ≤ B) :
    final ≤ A^(1/p) + B^(1/(3:ℝ)) := by
  let ea := fun j => if energy j then v j else 0
  let ib := fun j => if energy j then 0 else v j
  have h0 (j : J) : v j = ea j + ib j := by
    cases h : energy j <;> simp [ea,ib,h]
  have hsum : (∑ j,w j*v j) = (∑ j,w j*ea j)+(∑ j,w j*ib j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_add,← h0]
  rw [hsum] at hfinal
  have ha := mean_le_rpow_of_moment w ea p A hw hw1
    (fun j => by unfold ea; split <;> simp [hv]) hp hA
  have hb := mean_le_rpow_of_moment w ib 3 B hw hw1
    (fun j => by unfold ib; split <;> simp [hv]) (by norm_num) hB
  exact hfinal.trans (add_le_add ha hb)

end
end Nightfall.GEv6.LatentProjection
