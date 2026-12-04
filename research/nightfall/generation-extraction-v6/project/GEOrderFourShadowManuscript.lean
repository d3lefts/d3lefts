import GEConcreteShadowEntropy
import GEOrderFourLocalityFive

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
  obtain ⟨H,hH,ha,h⟩ := locality3_linear_shadow_entropy.1
  exact order_four_shadow_bracket_from_hidden 3 (by decide) 9 10
    order_four_shadow3_entropy_bits H hH ha h

theorem manuscript_order_four_shadow4_bounds :
    Real.log (41984/5 : ℝ) / Real.log 2 ≤ orderFourShadowBits 4 ∧
      orderFourShadowBits 4 ≤ 14 := by
  obtain ⟨H,hH,ha,h⟩ := locality4_linear_shadow_entropy.1
  exact order_four_shadow_bracket_from_hidden 4 (by decide) _ 14
    order_four_shadow4_entropy_bits H hH ha h

theorem manuscript_order_four_shadow5_exact : orderFourShadowBits 5 = 14 := by
  unfold orderFourShadowBits
  rw [orderFour_locality5_wyner_infimum]
  exact (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').2 rfl

end Nightfall.GEv6
