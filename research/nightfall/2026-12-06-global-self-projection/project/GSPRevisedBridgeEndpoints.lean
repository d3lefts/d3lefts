import GSPRevisedBridgeStatements
import GSPRevisedCodingEndpoints
import Mathlib.Topology.Algebra.Monoid

namespace Nightfall.GSP.RevisedBridge
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Information
open Nightfall.GSP.AffineInformation Nightfall.GSP.RevisedCoding Nightfall.GEv6
open scoped BigOperators
open Filter
noncomputable section

theorem predictive_prefix_rate : Frozen_predictive_prefix_rate := by
  intro K I _ _ _ X _ _ _ _ _ _ A C M offset _ _ _ _ p hp hp1
  classical
  let q : (i : I) → (localRows C M i →ₗ[K] K) → ℝ :=
    fun i => sliceMass (rowEvalMap (localRows C M i)) (p i)
  let qY : (predictRows C M →ₗ[K] K) → ℝ :=
    sliceMass (rowEvalMap (predictRows C M)) (prodMass p)
  change Tendsto (fun m : ℕ =>
    ((∑ i, optimalLength (blockMass (q i) m)) - optimalLength (blockMass qY m)) / (m : ℝ))
    atTop (nhds (conditionalWyner (rowEvalMap (predictRows C M)) (prodMass p) / Real.log 2))
  have hq (i : I) : ∀ v, 0 ≤ q i v :=
    slice_nonneg _ _ (hp i)
  have hq1 (i : I) : ∑ v,q i v = 1 :=
    (slice_mass_total _ _).trans (hp1 i)
  have hprod (x : Plant X) : 0 ≤ prodMass p x := by
    unfold prodMass
    exact Finset.prod_nonneg (fun i _ => hp i (x i))
  have hprod1 : ∑ x : Plant X,prodMass p x = 1 := by
    rw [prodMass_sum]
    simp [hp1]
  have hy : ∀ v,0 ≤ qY v := slice_nonneg _ _ hprod
  have hy1 : ∑ v,qY v = 1 := (slice_mass_total _ _).trans hprod1
  have hlocal (i : I) : Tendsto
      (fun m : ℕ => optimalLength (blockMass (q i) m) / (m : ℝ))
      atTop (nhds (entropyBits (q i))) :=
    (iid_prefix_rate _ (q i) (hq i) (hq1 i)).2
  have hcentral : Tendsto
      (fun m : ℕ => optimalLength (blockMass qY m) / (m : ℝ))
      atTop (nhds (entropyBits qY)) :=
    (iid_prefix_rate _ qY hy hy1).2
  have hs : Tendsto
      (fun m : ℕ => ∑ i,optimalLength (blockMass (q i) m) / (m : ℝ))
      atTop (nhds (∑ i,entropyBits (q i))) :=
    tendsto_finsetSum _ (fun i _ => hlocal i)
  rw [predictive_nonuniform_wyner C M offset p hp hp1]
  simpa only [sub_div, Finset.sum_div, entropyBits, q, qY] using hs.sub hcentral

section Tensor
open Nightfall.GSP.TensorMarginal

theorem code_zero : ∀ n : ℕ, InCode n (0 : Site n → F) := by
  intro n
  induction n with
  | zero => trivial
  | succ n ih =>
    change (∀ i : Fin 3, InCode n (fun j => (0 : Site (n+1) → F) (i,j))) ∧
      ∀ j : Site n, ∑ i : Fin 3, (0 : Site (n+1) → F) (i,j) = 0
    refine ⟨fun _ => ih, ?_⟩
    intro j
    change (∑ _ : Fin 3, (0 : F)) = 0
    exact Finset.sum_const_zero

theorem normalized_tensor_marginal : Frozen_normalized_tensor_marginal := by
  intro n
  classical
  have hc : 0 < codeCount n := by
    apply Finset.card_pos.mpr
    exact ⟨0, by simp [codeCount,codeWords,code_zero]⟩
  have hcR : 0 < (codeCount n : ℝ) := by exact_mod_cast hc
  have hs : ((Real.sqrt (codeCount n : ℝ))⁻¹)^2 = (codeCount n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hcR.le]
  refine ⟨hc, ?_, ?_, ?_⟩
  · calc
      (∑ x : Site n → F,amplitude n x ^ 2) =
        ∑ x : Site n → F,if InCode n x then (codeCount n : ℝ)⁻¹ else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : InCode n x <;> simp [amplitude,hx,hs]
      _ = ∑ x ∈ codeWords n, (codeCount n : ℝ)⁻¹ := by
          rw [codeWords,Finset.sum_filter]
      _ = (codeCount n : ℝ) * (codeCount n : ℝ)⁻¹ := by
          simp [codeCount,Finset.sum_const,nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hcR.ne'
  · intro x y
    by_cases hx : InCode n x <;> by_cases hy : InCode n y <;>
      simp [amplitude,coherent,codeProb,hx,hy,← pow_two,hs]
  · intro J hJ a a'
    exact tensor_partial_trace_equal n J hJ (codeProb n) a a'

end Tensor

section Static
open Nightfall.GSP.StaticCode

theorem seeded_static_transcripts : Frozen_seeded_static_transcripts := by
  intro I R _ _ _ C _ d t hd ht q trace causal distinct actual seedMass hseed htotal a
  have h (r : R) : sliceMass (trace r) (uniform C) a = uniform (Fin t → F) a :=
    congrFun (adaptive_short_transcripts C d t hd ht (q r) (causal r) (distinct r) (trace r) (actual r)) a
  simp_rw [h]
  rw [← Finset.sum_mul,htotal,one_mul]

end Static
end
end Nightfall.GSP.RevisedBridge
