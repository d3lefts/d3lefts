import Mathlib
open Lean Elab Command Meta
elab "#names " xs:str* : command => do
  let env ← getEnv
  let fs := xs.toList.map (·.getString)
  let ns := env.constants.map₁.toList.filterMap fun (n, _) =>
    let s := n.toString
    if fs.all (fun f => (s.splitOn f).length > 1) && !n.isInternal then some s else none
  logInfo m!"{ns}"
#print AbsolutelyContinuousOnInterval
#print AbsolutelyContinuousOnInterval.disjWithin
#names "AbsolutelyContinuousOnInterval"
#check @AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
#check @AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero
#check @IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
#check @IntervalIntegrable.ae_hasDerivAt_integral
#check @MeasureTheory.integral_integral_swap
#check @intervalIntegral.hasSum_integral_of_dominated_convergence
#check @norm_le_gronwallBound_of_norm_deriv_right_le
#check @MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
#check @Continuous.integral_hasStrictDerivAt
#check @Finset.induction_on_min
#check @LinearMap.IsPositive
#check @LinearMap.trace_eq_sum_inner
#check @LinearMap.IsSymmetric.eigenvectorBasis
#names "piFinSuccAbove" "volume"
#names "ae_lineDifferentiableAt"
#names "measurable_lineDeriv"
#names "LipschitzOnWith" "bsolutelyContinuousOnInterval"
