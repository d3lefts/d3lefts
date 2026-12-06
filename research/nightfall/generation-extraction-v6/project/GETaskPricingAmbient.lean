import GETaskPricingEvent
import GEQuantumSliceOptimum

namespace Nightfall.GEv6.TaskPricing
open Finset
noncomputable section
variable {W U : Type} [Fintype W] [Fintype U] [DecidableEq U]

/-- Put an arbitrary joint law into one affine slice of the center space,
without constraining the independent optimization problem to that slice. -/
def embedCenter (u : U) (P : W × W → ℝ) (v : W × (W × U)) : ℝ :=
  if v.2.2 = u then P (v.1,v.2.1) else 0

theorem embed_center_nonnegative (u : U) (P : W × W → ℝ)
    (hP : ∀ v, 0 ≤ P v) (v : W × (W × U)) :
    0 ≤ embedCenter u P v := by
  unfold embedCenter
  split <;> simp [hP]

theorem embed_center_left (u : U) (P : W × W → ℝ) (w : W) :
    ∑ z, embedCenter u P (w,z) = ∑ z, P (w,z) := by
  rw [Fintype.sum_prod_type]
  simp [embedCenter, Finset.sum_ite_eq']

theorem embed_center_right (u : U) (P : W × W → ℝ) (z : W × U) :
    ∑ w, embedCenter u P (w,z) = if z.2 = u then ∑ w, P (w,z.1) else 0 := by
  by_cases hz : z.2 = u <;> simp [embedCenter,hz]

theorem embed_center_total (u : U) (P : W × W → ℝ) :
    ∑ v, embedCenter u P v = ∑ v, P v := by
  calc
    _ = ∑ w, ∑ z, embedCenter u P (w,z) := Fintype.sum_prod_type _
    _ = ∑ w, ∑ z, P (w,z) := by simp_rw [embed_center_left]
    _ = _ := (Fintype.sum_prod_type _).symm

theorem embed_center_kl (u : U) (P Q : W × W → ℝ) :
    Nightfall.GEv6.Extraction.klDiv (embedCenter u P) (embedCenter u Q) =
      Nightfall.GEv6.Extraction.klDiv P Q := by
  unfold Nightfall.GEv6.Extraction.klDiv
  rw [← embed_center_total u]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v.2.2 = u <;> simp [embedCenter,h]

section Geometry
variable [AddCommGroup W] [AddCommGroup U] [DecidableEq W]
variable {A : Type} [Fintype A] [DecidableEq A]
open Nightfall.GEv6.SliceCircuit Nightfall.AllOrder.Quantum

/-- Actual covered targets at any center, including those outside W. -/
def coveredTargets (label : A → W × U) (t : ℕ) (z : W × U) : Finset W :=
  univ.filter fun x => (x+z.1,z.2) ∈ queryBall label t

theorem covered_targets_card (label : A → W × U) (t : ℕ) (z : W × U) :
    (coveredTargets label t z).card = (taskSlice (queryBall label t) z.2).card := by
  classical
  apply Finset.card_bij (fun x _ => x + z.1)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2⟩
  · intro x hx y hy h
    exact add_right_cancel h
  · intro y hy
    refine ⟨y-z.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,sub_add_cancel _ _⟩
    simpa only [sub_add_cancel] using (Finset.mem_filter.mp hy).2

theorem covered_targets_upper (label : A → W × U) (t : ℕ) (z : W × U) :
    (coveredTargets label t z).card ≤ maxSliceSize label t := by
  rw [covered_targets_card]
  exact slice_le_max label t z.2

theorem embed_center_success (label : A → W × U) (t : ℕ) (u : U)
    (P : W × W → ℝ) :
    eventMass (fun v : W × (W × U) => decide (v.1 ∈ coveredTargets label t v.2))
      true (embedCenter u P) =
    eventMass (fun v : W × W => decide (v.1+v.2 ∈ taskSlice (queryBall label t) u))
      true P := by
  unfold eventMass
  rw [← embed_center_total u]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v.2.2 = u
  · simp [eventPart,embedCenter,h,coveredTargets,taskSlice]
  · simp [eventPart,embedCenter,h]

end Geometry
end
end Nightfall.GEv6.TaskPricing
