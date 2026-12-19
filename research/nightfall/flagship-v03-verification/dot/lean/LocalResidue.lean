import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace Nightfall.PrimeZeta

/-- At a zero of finite order the scaled logarithmic derivative has principal
part r / (m * (w - a)). The remaining germ is analytic at a. -/
theorem scaled_logDeriv_local
    (f : ℂ → ℂ) (m a : ℂ) (r : ℕ) (hm : m ≠ 0)
    (hf : AnalyticAt ℂ f (m * a))
    (hr : analyticOrderAt f (m * a) = r) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧
      ∀ᶠ w in 𝓝[≠] a, logDeriv f (m * w) = (r : ℂ) / (m * (w - a)) + G w := by
  obtain ⟨g, hg, hg0, hfactor⟩ := hf.analyticOrderAt_eq_natCast.mp hr
  let G : ℂ → ℂ := fun w => logDeriv g (m * w)
  have hlinear : AnalyticAt ℂ (fun w : ℂ => m * w) a := by fun_prop
  have hgld : AnalyticAt ℂ (logDeriv g) (m * a) := hg.deriv.div hg hg0
  refine ⟨G, hgld.comp hlinear, ?_⟩
  have hloc : f =ᶠ[𝓝 (m * a)] fun z => (z - m * a) ^ r * g z := by
    simpa only [Filter.EventuallyEq, smul_eq_mul] using hfactor
  let P : ℂ → ℂ := fun z => z - m * a
  have hder := (logDeriv_congr_nhds hloc).comp_tendsto hlinear.continuousAt.tendsto
  have hgn : ∀ᶠ w in 𝓝 a, g (m * w) ≠ 0 :=
    (hg.continuousAt.comp hlinear.continuousAt).eventually_ne hg0
  have hgd : ∀ᶠ w in 𝓝 a, DifferentiableAt ℂ g (m * w) :=
    hlinear.continuousAt.tendsto.eventually
      (hg.eventually_analyticAt.mono (fun _ h => h.differentiableAt))
  filter_upwards [hder.filter_mono nhdsWithin_le_nhds,
    hgn.filter_mono nhdsWithin_le_nhds, hgd.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w he hgw hdw hw
  have hw' : w ≠ a := hw
  have hP : P (m * w) ≠ 0 := by
    dsimp [P]
    rw [← mul_sub]
    exact mul_ne_zero hm (sub_ne_zero.mpr hw')
  have hPd : DifferentiableAt ℂ P (m * w) := by dsimp [P]; fun_prop
  change logDeriv f (m * w) = (r : ℂ) / (m * (w - a)) + logDeriv g (m * w)
  simp only [Function.comp_apply] at he
  rw [he]
  change logDeriv (fun z => P z ^ r * g z) (m * w) = _
  rw [logDeriv_fun_mul (f := fun z : ℂ => P z ^ r) (g := g) _
    (pow_ne_zero _ hP) hgw (hPd.pow r) hdw, logDeriv_fun_pow hPd]
  have hPder : deriv P (m * w) = 1 := by simp [P]
  simp only [logDeriv_apply, hPder, P, ← mul_sub, mul_one_div]

#print axioms scaled_logDeriv_local
end Nightfall.PrimeZeta
