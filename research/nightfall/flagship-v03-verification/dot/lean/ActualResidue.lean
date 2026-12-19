import LocalResidue
import LogDerivTail
import Mathlib.Analysis.Normed.Module.Connected

open Complex Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction
namespace Nightfall.PrimeZeta

noncomputable def mobiusLogDerivSeries (w : ℂ) : ℂ :=
  ∑' m : ℕ, mobiusLogDeriv m w

noncomputable def scaledResidue (w : ℂ) (m : ℕ) : ℂ :=
  (moebius m : ℂ) * (analyticOrderNatAt riemannZeta ((m : ℂ) * w) : ℂ) / (m : ℂ)

/-- Finite order here is a theorem about the actual zeta function, not a hypothesis. -/
theorem zeta_order_finite {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hconnected : IsConnected ({(1 : ℂ)}ᶜ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 1
  have h2 : (2 : ℂ) ∈ (({(1 : ℂ)} : Set ℂ)ᶜ) := by norm_num
  have hζ2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have h0 : analyticOrderAt riemannZeta (2 : ℂ) = 0 :=
    (analyticOn_riemannZeta _ h2).analyticOrderAt_eq_zero.mpr hζ2
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    hconnected.isPreconnected h2 hz (by rw [h0]; simp)

theorem scaled_mobius_logDeriv_local (w : ℂ) (hw : w.im ≠ 0) (m : ℕ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      ∀ᶠ z in 𝓝[≠] w, mobiusLogDeriv m z = scaledResidue w m / (z-w) + G z := by
  by_cases hm : m = 0
  · subst m
    refine ⟨0, by fun_prop, Filter.Eventually.of_forall fun z => ?_⟩
    simp [mobiusLogDeriv,scaledResidue]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hone : (m : ℂ) * w ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [mul_im] at him
    exact him.elim hm hw
  have hf := analyticOn_riemannZeta _ hone
  have hr := Nat.cast_analyticOrderNatAt (zeta_order_finite hone)
  obtain ⟨G,hG,he⟩ := scaled_logDeriv_local riemannZeta (m:ℂ) w _ hmC hf hr.symm
  refine ⟨fun z => (moebius m : ℂ) * G z, analyticAt_const.mul hG, ?_⟩
  filter_upwards [he] with z hz
  rw [mobiusLogDeriv, hz, scaledResidue, mul_add, ← mul_div_assoc, div_div]

/-- The actual Möbius logarithmic-derivative series has the finite local
principal part. The cutoff is computable once a positive lower bound on Re(w)
is given. This does not yet identify the series with the derivative of P. -/
theorem mobiusLogDerivSeries_local (w : ℂ) (hw : w.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (hwa : a < w.re) (N : ℕ)
    (hN : 2 ≤ (N : ℝ) * a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧
      ∀ᶠ z in 𝓝[≠] w, mobiusLogDerivSeries z =
        (∑ m ∈ Finset.range N, scaledResidue w m) / (z-w) + G z := by
  classical
  choose G hG he using scaled_mobius_logDeriv_local w hw
  let T : ℂ → ℂ := fun z => ∑' j : ℕ, mobiusLogDeriv (j+N) z
  refine ⟨fun z => (∑ m ∈ Finset.range N, G m z) + T z, ?_, ?_⟩
  · exact (Finset.analyticAt_fun_sum _ (fun m _ => hG m)).add
      (analyticOnNhd_mobiusLogDeriv_tail ha N hN w hwa)
  have hCut : ∀ᶠ z in 𝓝 w, ∑' m : ℕ, mobiusLogDeriv m z =
      (∑ m ∈ Finset.range N, mobiusLogDeriv m z) + T z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hwa] with z hz
    exact (mobiusLogDeriv_tail_summable ha N hN z hz |>.sum_add_tsum_nat_add N).symm
  have hF := (Finset.range N).eventually_all.mpr (fun m _ => he m)
  filter_upwards [hCut.filter_mono nhdsWithin_le_nhds, hF] with z hz hzF
  unfold mobiusLogDerivSeries
  rw [hz]
  have hs : ∑ m ∈ Finset.range N, mobiusLogDeriv m z =
      ∑ m ∈ Finset.range N, (scaledResidue w m / (z-w) + G m z) :=
    Finset.sum_congr rfl hzF
  rw [hs, Finset.sum_add_distrib, Finset.sum_div, add_assoc]

#print axioms mobiusLogDerivSeries_local
end Nightfall.PrimeZeta
