import Mathlib
open Lean Meta Elab Command

/-- development probe: list declarations whose name contains all the given fragments -/
def hasAll (s : String) (ps : List String) : Bool := ps.all fun p => (s.splitOn p).length > 1

elab "#names " ps:str* : command => do
  let env ← getEnv
  let l := ps.toList.map (·.getString)
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    let s := n.toString
    if hasAll s l then out := out.push s
  logInfo m!"{l}: {out.size}\n{String.intercalate "\n" (out.qsort (· < ·)).toList |>.take 9000}"

#names "AbsolutelyContinuousOnInterval"
#names "raceNorm"
#names "artialTrace"
#names "chatten"
#names "traceRight"
#names "traceLeft"
#names "ronwall"
#names "Kernel.traj"
#names "aximal_ineq"
#names "maximal" "MeasureTheory"
#names "Carath" "ODE"
#names "ae_hasDerivAt"
#names "LebesgueDifferentiation"
#names "hasDerivAt_exp"
#names "lTensor" "ker"
#names "rTensor" "ker"
#names "TensorProduct" "map" "_inf"
#names "quotTensorEquivQuotSMul"
#names "quotientTensor"
#names "AddChar" "inearIndependent"
#names "rank_eq_finrank_span"
#names "submoduleOf"
#names "PosSemidef" "sqrt"
#names "Kronecker" "trace"
#names "Lipschitz" "comp" "AbsolutelyContinuous"
#names "integral_divergence"
#names "ContractingWith" "fixedPoint"
#check @MeasureTheory.Integrable.integral_prod_left
#check @Submodule.exact_subtype_mkQ
#check @rTensor_exact
#check @lTensor_exact
#check @Module.Flat.rTensor_preserves_injective_linearMap
#check @Submodule.quotEquivOfEqBot
#check @Matrix.IsHermitian.eigenvectorBasis
#check @Matrix.IsHermitian.spectral_theorem
#check @ProbabilityTheory.cond_apply
#check @MeasureTheory.Integrable.induction
#check @LinearMap.finrank_range_add_finrank_ker
#check @Matrix.blockDiagonal
