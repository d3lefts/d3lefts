import Mathlib
open Lean Meta Elab Command
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let s := n.toString
    let has (t : String) := (s.splitOn t).length > 1
    if has "eftDerived" || has "orseshoe" || has "CategoryTheory.Tor" || has "Module.Tor" || has "ModuleCat.Tor" then
      if has "._" || has "match" || has "proof" then continue
      out := out.push s
  logInfo (String.intercalate "\n" out.toList)
open Matrix in
#check @Matrix.IsHermitian.spectral_theorem
#check @Matrix.IsHermitian.trace_eq_sum_eigenvalues
#check @Matrix.PosSemidef.diag_nonneg
#check @Matrix.PosSemidef.trace_nonneg
#check @Matrix.posSemidef_iff_eq_conjTranspose_mul_self
#check @Unitary.conjStarAlgAut_apply
#check @Submodule.finrank_quotient_add_finrank
#check @Submodule.submoduleOfEquivOfLe
#check @Submodule.finrank_sup_add_finrank_inf_eq
#check @Real.sum_mul_le_sqrt_mul_sqrt
#print CategoryTheory.Tor'
#print CategoryTheory.Tor
