import TC31Simulation

/-! Statement bridges for the exact v3.1 PDF recovered from Library.
No new assumptions or compiler changes. Source candidate; replay required. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV21 (Binary F2 secretSigns pair pair_add_left binary_cases risk tv HasDegree)
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]

theorem secretSigns_eq_iff_pair (g : I → P → Binary) (s t : P → Binary) :
    secretSigns g s = secretSigns g t ↔ ∀ i, pair s (g i) = pair t (g i) := by
  constructor
  · intro h i
    have hi := congrFun h i
    rcases binary_cases (pair s (g i)) with h0|h1 <;>
      rcases binary_cases (pair t (g i)) with h2|h3 <;>
      simp_all [secretSigns]
  · intro h
    funext i
    simp [secretSigns,h i]

theorem secretSigns_translate_iff (g : I → P → Binary) (s t v : P → Binary) :
    secretSigns g (s+v) = secretSigns g (t+v) ↔ secretSigns g s = secretSigns g t := by
  rw [secretSigns_eq_iff_pair,secretSigns_eq_iff_pair]
  constructor
  · intro h i
    exact add_right_cancel (by simpa only [pair_add_left] using h i)
  · intro h i
    rw [pair_add_left,pair_add_left,h i]

/-- The uniform secret pushforward has exactly equal mass on every image point,
including repeated or zero rows. Thus it is the uniform character-subgroup law
used by the manuscript, not an extra probabilistic hypothesis. -/
theorem tensorLaw_equal_on_image (g : I → P → Binary) (s t : P → Binary) :
    tensorLaw g (secretSigns g s) = tensorLaw g (secretSigns g t) := by
  classical
  let v := t-s
  have hv : s+v=t := by dsimp [v]; abel
  let shift : (P → Binary) ≃ (P → Binary) :=
    { toFun := fun u => u+v
      invFun := fun u => u-v
      left_inv := fun u => add_sub_cancel_right u v
      right_inv := fun u => sub_add_cancel u v }
  unfold tensorLaw
  apply Fintype.sum_equiv shift
  intro u
  have he : secretSigns g (u+v) = secretSigns g t ↔
      secretSigns g u = secretSigns g s := by
    simpa only [hv] using secretSigns_translate_iff g u s v
  change (if secretSigns g u = secretSigns g s then
      1/(Fintype.card (P → Binary):ℝ) else 0) =
    (if secretSigns g (u+v) = secretSigns g t then
      1/(Fintype.card (P → Binary):ℝ) else 0)
  rw [he]

theorem tensorLaw_zero_off_image (g : I → P → Binary) (x : I → Bool)
    (hx : ¬∃ s, secretSigns g s=x) : tensorLaw g x=0 := by
  classical
  unfold tensorLaw
  apply Finset.sum_eq_zero
  intro s _
  rw [if_neg (fun h => hx ⟨s,h⟩)]

end
end Nightfall.TC31

#print axioms Nightfall.TC31.secretSigns_translate_iff
#print axioms Nightfall.TC31.tensorLaw_equal_on_image
#print axioms Nightfall.TC31.tensorLaw_zero_off_image
