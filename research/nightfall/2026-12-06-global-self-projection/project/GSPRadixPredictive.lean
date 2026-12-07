import GSPRevisedBridgeStatements
import GSPRadixSourceCoding
import Mathlib.Topology.Algebra.Monoid

namespace Nightfall.GSP.RevisedBridge
open Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.Information
open Nightfall.GSP.AffineInformation Nightfall.GSP.RevisedCoding Nightfall.GEv6
open scoped BigOperators
open Filter
noncomputable section

def Frozen_radix_predictive_prefix_rate (D : ℕ) : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    {A : Type} (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)]
    (p : (i : I) → X i → ℝ), (∀ i x,0≤p i x) → (∀ i,∑ x,p i x=1) →
    let q := fun i => sliceMass (rowEvalMap (localRows C M i)) (p i)
    let qY := sliceMass (rowEvalMap (predictRows C M)) (prodMass p)
    Filter.Tendsto (fun m : ℕ =>
      ((∑ i, optimalRadix D (blockMass (q i) m)) - optimalRadix D (blockMass qY m)) / (m : ℝ))
      Filter.atTop (nhds (conditionalWyner (rowEvalMap (predictRows C M)) (prodMass p) / Real.log D))

theorem radix_predictive_prefix_rate (D : ℕ) (hD : 1 < D) : Frozen_radix_predictive_prefix_rate D := by
  intro K I _ _ _ X _ _ _ _ _ _ A C M offset _ _ _ _ p hp hp1
  classical
  let q : (i : I) → (localRows C M i →ₗ[K] K) → ℝ :=
    fun i => sliceMass (rowEvalMap (localRows C M i)) (p i)
  let qY : (predictRows C M →ₗ[K] K) → ℝ :=
    sliceMass (rowEvalMap (predictRows C M)) (prodMass p)
  change Tendsto (fun m : ℕ =>
    ((∑ i, optimalRadix D (blockMass (q i) m)) - optimalRadix D (blockMass qY m)) / (m : ℝ))
    atTop (nhds (conditionalWyner (rowEvalMap (predictRows C M)) (prodMass p) / Real.log D))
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
      (fun m : ℕ => optimalRadix D (blockMass (q i) m) / (m : ℝ))
      atTop (nhds (entropyRadix D (q i))) :=
    (radix_iid_prefix_rate D hD _ (q i) (hq i) (hq1 i)).2
  have hcentral : Tendsto
      (fun m : ℕ => optimalRadix D (blockMass qY m) / (m : ℝ))
      atTop (nhds (entropyRadix D qY)) :=
    (radix_iid_prefix_rate D hD _ qY hy hy1).2
  have hs : Tendsto
      (fun m : ℕ => ∑ i,optimalRadix D (blockMass (q i) m) / (m : ℝ))
      atTop (nhds (∑ i,entropyRadix D (q i))) :=
    tendsto_finsetSum _ (fun i _ => hlocal i)
  rw [predictive_nonuniform_wyner C M offset p hp hp1]
  simpa only [sub_div, Finset.sum_div, entropyRadix, q, qY] using hs.sub hcentral

end
end Nightfall.GSP.RevisedBridge
