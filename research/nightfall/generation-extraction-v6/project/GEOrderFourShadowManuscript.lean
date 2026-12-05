import GEConcreteShadowEntropy
import GEOrderFourAmbientOptimum

/-! The order-four entropy/ambient Wyner bridge at manuscript scale,
with the actual feasible witnesses and real-infimum side conditions. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.Route1Polylog

noncomputable def orderFourShadowBits (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ p : (OrderFourCoord → Bool) → ℝ, (∀ w, 0 ≤ p w) ∧
    (∑ w, p w = 1) ∧ orderFourAmbientMatch k p ∧ wynerCI p = v} / Real.log 2

theorem order_four_shadow_bracket_from_hidden (k : ℕ) (hk : 3 ≤ k)
    (a c : ℝ) (hlo : ∀ q : Mask16 → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      shadowVanish k q → a ≤ entropy q / Real.log 2)
    (H : Finset Mask16) (hH : XorSpace H) (ha : avoidsRankBall k H)
    (hh : entropy (annihilatorLaw H) = c * Real.log 2) :
    a ≤ orderFourShadowBits k ∧ orderFourShadowBits k ≤ c := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold orderFourShadowBits
  rw [orderFour_marginal_wyner_infimum k hk]
  let V : Set ℝ := {v | ∃ q : Mask16 → ℝ, (∀ x, 0 ≤ q x) ∧
      (∑ x, q x = 1) ∧ shadowVanish k q ∧ entropy q = v}
  have hv : c * Real.log 2 ∈ V :=
    ⟨annihilatorLaw H,annihilator_law_nonnegative H hH,annihilator_law_total H hH,
      annihilator_law_shadow k H ha,hh⟩
  have hl : ∀ z ∈ V, a * Real.log 2 ≤ z := by
    rintro z ⟨q,hq,hq1,hm,rfl⟩
    exact (le_div_iff₀ hlog).mp (hlo q hq hq1 hm)
  change a ≤ sInf V / Real.log 2 ∧ sInf V / Real.log 2 ≤ c
  exact ⟨(le_div_iff₀ hlog).mpr (le_csInf ⟨_,hv⟩ hl),
    (div_le_iff₀ hlog).mpr (csInf_le ⟨_,hl⟩ hv)⟩

theorem manuscript_order_four_shadow3_bounds :
    9 ≤ orderFourShadowBits 3 ∧ orderFourShadowBits 3 ≤ 10 := by
  let H := (spanMaskList locality3Basis).toFinset
  have hH : XorSpace H := spanMask_space _
  have ha : avoidsRankBall 3 H := spanMask_avoids _ _ locality3_witness_rank
  have hc : H.card = 64 := locality3_witness_card
  have h : entropy (annihilatorLaw H) = 10 * Real.log 2 := by
    rw [annihilator_law_entropy H hH, hc]
    have hlog : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
      norm_num
    norm_num at hlog ⊢ <;> exact hlog
  exact order_four_shadow_bracket_from_hidden 3 (by decide) 9 10
    order_four_shadow3_entropy_bits H hH ha h

theorem manuscript_order_four_shadow4_bounds :
    Real.log (41984/5 : ℝ) / Real.log 2 ≤ orderFourShadowBits 4 ∧
      orderFourShadowBits 4 ≤ 14 := by
  obtain ⟨H,hH,ha,h⟩ := locality4_linear_shadow_entropy.1
  exact order_four_shadow_bracket_from_hidden 4 (by decide) _ 14
    order_four_shadow4_entropy_bits H hH ha h


theorem manuscript_order_four_avoiding3_bracket :
    (∃ H : Finset Mask16, XorSpace H ∧ avoidsRankBall 3 H ∧ H.card = 64) ∧
    (∀ H : Finset Mask16, XorSpace H → avoidsRankBall 3 H → H.card ≤ 128) := by
  refine ⟨⟨(spanMaskList locality3Basis).toFinset,spanMask_space _,
    spanMask_avoids _ _ locality3_witness_rank,locality3_witness_card⟩,?_⟩
  intro H hH ha
  have h := order_four_shadow3_collision (annihilatorLaw H)
    (annihilator_law_nonnegative H hH) (annihilator_law_total H hH)
    (annihilator_law_shadow 3 H ha)
  rw [annihilator_law_collision] at h
  exact_mod_cast (show (H.card : ℝ) ≤ 128 by linarith)

end Nightfall.GEv6
