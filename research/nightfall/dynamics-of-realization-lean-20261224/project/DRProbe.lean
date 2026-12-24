import Mathlib
open Lean Meta Elab Command
elab "#names " ps:str* : command => do
  let env ← getEnv
  let l := ps.toList.map (·.getString)
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    let s := n.toString
    if l.all fun p => (s.splitOn p).length > 1 then out := out.push s
  logInfo m!"{l}: {out.size}\n{String.intercalate "\n" (out.qsort (· < ·)).toList}"
#names "bsolutelyContinuousOnInterval" "ntegral"
#names "LipschitzOnWith" "ounded"
#names "iUnion" "measure" "onotone"
#print AbsolutelyContinuousOnInterval
#check @AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
#check @AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero
#check @AbsolutelyContinuousOnInterval.fun_smul
#check @AbsolutelyContinuousOnInterval.ae_differentiableAt
#check @AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter
#check @AbsolutelyContinuousOnInterval.intervalIntegrable_deriv
#check @IntervalIntegrable.ae_hasDerivAt_integral
#check @MeasureTheory.integral_integral_swap
#check @MeasureTheory.Measure.prod_restrict
#check @intervalIntegral.sum_integral_adjacent_intervals
#check @MeasureTheory.tendsto_measure_iUnion_atTop
#check @intervalIntegral.norm_integral_le_integral_norm
#check @hasDerivAt_exp_smul_const
#check @TensorProduct.isBaseChange
#check @Submodule.finrank_quotient_add_finrank
#check @MeasureTheory.submartingale_iff
#names "ContinuousMap" "completeSpace"
#names "integral_smul_const"
#names "Set.Finite" "isCompact_convexHull"
#names "convolution" "integral"
#names "adjoint" "norm"  "ContinuousLinearMap"
