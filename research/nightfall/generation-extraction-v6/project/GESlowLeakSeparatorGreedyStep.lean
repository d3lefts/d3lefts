import GESlowLeakSeparatorQ2Source
import PaperVISquaredEnergy

namespace Nightfall.GEv6
open Finset Nightfall.PaperVI Nightfall.QuadraticWynerQ2SourceBridge
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.EfronStein Nightfall.Route1Polylog
open Nightfall.Observability.ActualProductMergeTower (originalMass)
open Nightfall.Observability.ActualSourceANOVA
open Nightfall.Observability.ActualSourceVarianceEnergy
open Nightfall.Observability.ActualSourceInfluenceEnergy
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]

/-- Product variance lies below the total heat-bath energy with the same
positive-support source law and the same normalization. -/
theorem separator_product_variance_le_energy
    (p : I → A → ℝ) (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (g : (I → A) → ℝ) : pvar p g ≤ Itot p g := by
  classical
  let E : Finset I → ℝ := fun S => ∑ x : I → A, originalMass p x * (Nightfall.Observability.ActualSourceANOVA.esComp p S g x)^2
  have hE0 : ∀ S, 0 ≤ E S := by
    intro S
    exact Finset.sum_nonneg fun x _ => mul_nonneg
      (show 0 ≤ originalMass p x from prodMass_nonneg' p hp0 x) (sq_nonneg _)
  have hi : ∀ i, pinfl p g i = ∑ S : Finset I, if i ∈ S then E S else 0 := by
    intro i
    rw [route1_influence_eq_q2_source p hp1 g i]
    exact original_source_influence_eq_interaction_energy p hp1 g i
  have hv : pvar p g = ∑ S : Finset I, if S = ∅ then 0 else E S := by
    rw [route1_variance_eq_q2_source p g]
    exact actual_source_variance_es_energy p hp1 g
  have hcount (S : Finset I) :
      (∑ i : I, if i ∈ S then E S else 0) = (S.card : ℝ) * E S := by
    rw [← Finset.sum_filter]
    have he : (univ : Finset I).filter (fun i => i ∈ S) = S := by ext i; simp
    rw [he]
    simp [nsmul_eq_mul]
  unfold Itot
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp_rw [hcount]
  rw [hv]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst S
    simp
  · rw [if_neg hS]
    have hc : (1:ℝ) ≤ (S.card:ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    exact (one_mul (E S)).symm.le.trans (mul_le_mul_of_nonneg_right hc (hE0 S))

/-- On a product posterior a single legal maximizer gives the exact
energy decrement required by the separator budget. This is a statement
about the real coordinate sections, not a hypothetical drift oracle. -/
theorem separator_quadratic_product_greedy_step
    (p : I → A → ℝ) (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (g : (I → A) → ℝ) (B : ℝ) (hB : 0 < B) (hg : ∀ x, |g x| ≤ B)
    (hd : HasProdDegreeLE g 2) (R : Finset I) (hR : ∀ i ∈ R, Inv g i)
    (hpos : 0 < Itot p g) :
    ∃ j ∉ R, (∑ a, p j a * Itot p (sect g j a)) ≤ Itot p g -
      (Itot p g)^2 / (4*((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2) := by
  have hex : ∃ j, 0 < pinfl p g j := by
    by_contra! hh
    exact (not_le_of_gt hpos) (Finset.sum_nonpos fun j _ => hh j)
  obtain ⟨k,hk⟩ := hex
  letI : Nonempty I := ⟨k⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (univ : Finset I) (pinfl p g) univ_nonempty
  have hJ : 0 < pinfl p g j := hk.trans_le (hj k (mem_univ k))
  have hnot : j ∉ R := by
    intro h
    exact hJ.ne' (pinfl_inv p _ j (hR j h))
  let C : ℝ := (10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have htop : (pvar p g)^2 ≤ C*B^2*pinfl p g j :=
    separator_q2_original_product_premise p hp0 hp1 g B hB.le hg hd
      _ hJ.le fun i => hj i (mem_univ i)
  have hcap : Itot p g ≤ 2*pvar p g := by
    simpa using Itot_le_degree_var p hp0 hp1 g 2 hd
  have hs : (Itot p g)^2 ≤ (2*pvar p g)^2 := pow_le_pow_left₀ hpos.le hcap _
  have hsq : (Itot p g)^2 ≤ 4*C*B^2*pinfl p g j := by
    calc
      _ ≤ (2*pvar p g)^2 := hs
      _ = 4*((pvar p g)^2) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left htop (show (0:ℝ) ≤ 4 by norm_num) using 1
        ring
  have hdv : (Itot p g)^2/(4*C*B^2) ≤ pinfl p g j :=
    (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm (pinfl p g j) _] using hsq)
  refine ⟨j,hnot,?_⟩
  rw [sum_mul_Itot_sect p hp1 g j]
  exact sub_le_sub_left hdv _

end
end Nightfall.GEv6
