import GEInfoTree

namespace Nightfall.GEv6
open Finset
noncomputable section
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq Y] [DecidableEq Z]

def jointRead (c : X → Y) (d : X → Z) : X → Y × Z := fun x => (c x,d x)

theorem nested_slice_eq (c : X → Y) (d : X → Z) (p : X → ℝ) (y : Y) (z : Z) :
    sliceMass d (conditionalMass c p y) z =
      sliceMass (jointRead c d) p (y,z) / sliceMass c p y := by
  unfold sliceMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hc : c x = y <;> by_cases hd : d x = z <;>
    simp [jointRead,conditionalMass,hc,hd,sliceMass]

theorem paired_slice_eq_zero (c : X → Y) (d : X → Z) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (y : Y) (z : Z) (hy : sliceMass c p y = 0) :
    sliceMass (jointRead c d) p (y,z) = 0 := by
  unfold sliceMass
  apply Finset.sum_eq_zero
  intro x _
  by_cases hc : c x = y <;> by_cases hd : d x = z
  · have hh := slice_zero_atom c p hp y hy x
    simpa [jointRead,hc,hd] using hh
  all_goals simp [jointRead,hc,hd]

theorem nested_conditional_mass_eq (c : X → Y) (d : X → Z) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (y : Y) (z : Z) :
    conditionalMass d (conditionalMass c p y) z =
      conditionalMass (jointRead c d) p (y,z) := by
  funext x
  change (if d x=z then conditionalMass c p y x else 0) /
    sliceMass d (conditionalMass c p y) z =
    (if jointRead c d x=(y,z) then p x else 0) / sliceMass (jointRead c d) p (y,z)
  rw [nested_slice_eq]
  by_cases hy : sliceMass c p y = 0
  · simp [hy,paired_slice_eq_zero c d p hp y z hy]
  by_cases hz : sliceMass (jointRead c d) p (y,z) = 0
  · simp [hz]
  by_cases hc : c x = y <;> by_cases hd : d x = z <;>
    simp [jointRead,conditionalMass,hc,hd]
  field_simp

variable {T : Type*} [Fintype T]

theorem nested_child_weight_eq (c : X → Y) (d : X → Z) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) (y : Y) (z : Z) :
    childWeight d (childWeight c w Q y) (childRow c Q y) z =
      childWeight (jointRead c d) w Q (y,z) := by
  funext t
  change (w t * sliceMass c (Q t) y / sliceMass c (mixture w Q) y) *
    sliceMass d (childRow c Q y t) z /
      sliceMass d (mixture (childWeight c w Q y) (childRow c Q y)) z =
    w t * sliceMass (jointRead c d) (Q t) (y,z) /
      sliceMass (jointRead c d) (mixture w Q) (y,z)
  rw [child_output_mixture c w Q hQ y]
  unfold childRow
  rw [nested_slice_eq,nested_slice_eq]
  by_cases hy : sliceMass c (mixture w Q) y = 0
  · have hz := paired_slice_eq_zero c d (mixture w Q)
      (fun x => Finset.sum_nonneg (fun t _ => mul_nonneg (hw t) (hQ t x))) y z hy
      simp [hy,hz]
  · by_cases ht : sliceMass c (Q t) y = 0
    · simp [ht,paired_slice_eq_zero c d (Q t) (hQ t) y z ht]
    · by_cases hz : sliceMass (jointRead c d) (mixture w Q) (y,z) = 0
      · simp [hz]
      · field_simp

end
end Nightfall.GEv6
