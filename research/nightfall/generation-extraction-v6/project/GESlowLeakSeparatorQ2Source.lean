import QuadraticWynerQ2SourceBridge
import GESlowLeakSeparatorDrift

namespace Nightfall.GEv6
open Finset Nightfall.ProductSpace.RowBound Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.EfronStein
open Nightfall.QuadraticWynerQ2SourceBridge
noncomputable section

/-- Recover the numerical Q2 premise in the separator paper from the
stronger original-product theorem, preserving the actual law, influence
normalization, objective scale, degree and zero-mass atoms. -/
theorem separator_q2_original_product_premise
    {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
    (p : I → A → ℝ) (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (f : (I → A) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (hdegree : HasProdDegreeLE f 2)
    (M : ℝ) (hM : 0 ≤ M) (hI : ∀ i, pinfl p f i ≤ M) :
    (pvar p f)^2 ≤
      ((10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2)*B^2*M := by
  have hES : Nightfall.Observability.ActualSourceANOVA.ESDegreeLE p f 2 :=
    esDegree_of_prodDegree p f 2 hdegree
  have hcap (i : I) : Nightfall.Observability.ActualSourceInfluenceEnergy.sourceInfluence p f i ≤ M := by
    rw [← route1_influence_eq_q2_source p hp1 f i]
    exact hI i
  have hq := Nightfall.Observability.ActualSourceQ223802Terminal.actual_source_q2_23802_unconditional
    p hp0 hp1 f hES B hB hf M hM hcap
  rw [← route1_variance_eq_q2_source p f] at hq
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 := Real.sqrt_nonneg 2
  have h3 := Real.sqrt_nonneg 3
  have h2' : Real.sqrt 2 ≤ 3/2 := by nlinarith
  have h3' : Real.sqrt 3 ≤ 2 := by nlinarith
  have h3lo : 1 ≤ Real.sqrt 3 := by nlinarith
  let a : ℝ := (2 * (1 + Real.sqrt 2)) * Real.sqrt 3 + 11901/6250
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hal : a ≤ 12 := calc
    a ≤ 5*2 + 11901/6250 := by
      dsimp [a]
      have hL : 2*(1+Real.sqrt 2) ≤ (5:ℝ) := by linarith
      have ht : (2*(1+Real.sqrt 2))*Real.sqrt 3 ≤ (5:ℝ)*2 :=
        mul_le_mul hL h3' h3 (by norm_num)
      linarith only [ht]
    _ ≤ 12 := by norm_num
  have hk : a^2 ≤ (10+2*Real.sqrt 2)^2*(1+Real.sqrt 3)^2 := calc
    a^2 ≤ (12:ℝ)^2 := pow_le_pow_left₀ ha0 hal _
    _ ≤ (10:ℝ)^2 * 2^2 := by norm_num
    _ ≤ _ := mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (by norm_num) (by positivity)
  exact hq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (sq_nonneg B)) hM)

end
end Nightfall.GEv6
