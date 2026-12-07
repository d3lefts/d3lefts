import GSPExactExampleCompletion
import GSPRecurrentInformation
import GSPRelabel

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GSP.Examples Nightfall.GEv6 Nightfall.GSP.Information
open Nightfall.GSP.AffineInformation Nightfall.GSP.Relabel
noncomputable section

/-- Private lifted coordinates are local independent refinements of the
public cancellation registers. The optimized conditional Wyner cost,
not only the predictive alphabet cardinalities, is unchanged. -/
theorem lifted_wyner_53 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (k n d : ℕ) :
    let V := Fin n→K
    let W := LocalLift (Fin (d-1)) V
    conditionalWyner
      (fun x : Sum (Fin 3) (Fin k)→W=>cancelLabel (publicState (cancelPack x)))
      (uniform (Sum (Fin 3) (Fin k)→W)) = Real.log (Fintype.card V) := by
  classical
  dsimp only
  let V := Fin n→K
  let W := LocalLift (Fin (d-1)) V
  let I := Sum (Fin 3) (Fin k)
  let z : I→W→V := fun _=>Prod.fst
  let f : (I→V)→V×V := fun x=>cancelLabel (cancelPack x)
  have hz : ∀ i,Function.Surjective (z i) := fun i v=>⟨(v,0),rfl⟩
  have h := conditional_wyner_label_eq z hz (fun _=>uniform W)
    (fun _=>uniform_nonnegative W) (fun _=>uniform_total W) f
  rw [uniform_product] at h
  let L : W→ₗ[K] V := LinearMap.fst K V (Fin (d-1)→V)
  have hpush : sliceMass (labels z) (uniform (I→W))=uniform (I→V) := by
    rw [←uniform_product]
    change sliceMass (fun (x : I→W) i=>z i (x i)) (prodMass (fun _ : I=>uniform W))=uniform (I→V)
    rw [separate_label_law]
    have hl : ∀ i,sliceMass (z i) (uniform W)=uniform V := fun i=>
      uniform_linear_image L (hz i)
    simp_rw [hl]
    exact uniform_product
  rw [hpush] at h
  change conditionalWyner (fun x : I→W=>cancelLabel (publicState (cancelPack x))) (uniform (I→W))=conditionalWyner f (uniform (I→V)) at h
  rw [h]
  exact cancel_wyner_uniform (J:=Fin k) (V:=V) K

theorem lifted_symbol_costs (k n d : ℕ) (hk : 1≤k) (hn : 1≤n) (hd : 2≤d) :
    (k+3)*(d*n)=d*((k+3)*n) ∧
    (k+3)*n-3*n=k*n ∧
    (k+3)*n<(k+3)*(d*n) := by
  refine ⟨by ring,?_,?_⟩
  · have he : (k+3)*n=k*n+3*n := by ring
    omega
  · apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    have h : 1*n<d*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    simpa using h

end
end Nightfall.GSP.Manuscript
