import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Selected implications in the unified manuscript. -/
namespace Unified

section Relations
variable {X B Y : Type*} (D : X → B) (r : X → Y)
  (W : Type*) (U : W → X → X)

def sameFuture (x y : X) : Prop := ∀ w : W, D (U w x) = D (U w y)

theorem predictive (prod : W → W → W)
    (seq : ∀ a b x, U (prod a b) x = U a (U b x)) (a : W) (x y : X)
    (h : sameFuture D W U x y) : sameFuture D W U (U a x) (U a y) := by
  intro w
  simpa only [seq] using h (prod w a)

theorem leastRefinement (read : Y → B) (refines : ∀ x, D x = read (r x))
    (acts : W → Y → Y) (desc : ∀ w x, r (U w x) = acts w (r x))
    (x y : X) (h : r x = r y) : sameFuture D W U x y := by
  intro w
  rw [refines, refines (U w y), desc, desc, h]
end Relations

section Cancellation
variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
theorem cancellation (a : E →+ F) (b : F →+ G) (s : E → E)
    (t : F → F) (u : G → G) (x : E) :
    b (a (s x)) - u (b (a x)) = b (a (s x) - t (a x)) + (b (t (a x)) - u (b (a x))) := by
  rw [map_sub, sub_add_sub_cancel]
end Cancellation

theorem firstActive {α : Type*} (s : Finset α) (c : α → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ c i) (i : α) (hi : i ∈ s) (active : 0 < c i) :
    0 < ∑ j ∈ s, c j :=
  Finset.sum_pos' nonneg ⟨i, hi, active⟩

section Split
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

theorem waveSplit (d : ℝ) (hd : 1 < d) (V R : W) :
    (2 * (d-1))⁻¹ • ((-d) • V + (d-2) • R + d • (V + R)) = R := by
  have he : (-d) • V + (d-2) • R + d • (V+R) = (2*(d-1)) • R := by module
  rw [he, inv_smul_smul₀ (by linarith : 2*(d-1) ≠ 0)]

theorem degenerateSplit (V R : W) :
    (-1 : ℝ) • V + ((1 : ℝ)-2) • R = -(V+R) := by module
end Split

theorem differentiatedGrowth (r m b : ℕ) (h : r = m+b+1) :
    2*r+2 = r+m+b+3 := by omega
end Unified
#print axioms Unified.predictive
#print axioms Unified.leastRefinement
#print axioms Unified.cancellation
#print axioms Unified.firstActive
#print axioms Unified.waveSplit
#print axioms Unified.degenerateSplit
#print axioms Unified.differentiatedGrowth
