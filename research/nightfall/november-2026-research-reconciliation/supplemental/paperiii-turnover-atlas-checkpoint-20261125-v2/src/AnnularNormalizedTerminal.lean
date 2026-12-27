import AnnularDecoderTerminal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nightfall.AnnularAdaptiveConstruction
open Finset
noncomputable section
open Classical
variable {n : ℕ}

def historyMag (h : Fin n → ℝ) : Fin n → ℝ := fun j => Real.sqrt (h j)
def secondRow (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : Signal n :=
  (fun j => rowCoeff R i j (historyMag h), scale n R * (historyMag h i)^2/(4*R))
def rowLength (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : ℝ := radius (secondRow R i h)
def scaleSignal (c : ℝ) (x : Signal n) : Signal n := (fun j => c*x.1 j,c*x.2)
def unitRow (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : Signal n := scaleSignal (rowLength R i h)⁻¹ (secondRow R i h)
def dotSignal (x y : Signal n) : ℝ := (∑ j, x.1 j * y.1 j)+x.2*y.2

theorem historyMag_continuous : Continuous (historyMag (n:=n)) := by
  apply continuous_pi
  intro i
  exact Real.continuous_sqrt.comp (continuous_apply i)

theorem secondRow_continuous (R : ℝ) (i : Fin n) : Continuous (secondRow R i) := by
  unfold secondRow
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    exact (rowCoeff_continuous R i j).comp_continuous historyMag_continuous (fun h _ => Real.sqrt_nonneg (h _))
  · have hc : Continuous (fun h : Fin n → ℝ => historyMag h i) := (continuous_apply i).comp historyMag_continuous
    exact (continuous_const.mul (hc.pow 2)).div_const _

theorem radius_continuous : Continuous (radius (n:=n)) := by
  unfold radius
  apply Real.continuous_sqrt.comp
  fun_prop

theorem secondRow_length_ge_one (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : 1 ≤ rowLength R i h := by
  have hc := coord_le_radius (secondRow R i h) i
  simpa [rowLength,secondRow,rowCoeff] using hc

theorem rowLength_pos (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : 0 < rowLength R i h := zero_lt_one.trans_le (secondRow_length_ge_one R i h)

theorem unitRow_continuous (R : ℝ) (i : Fin n) : Continuous (unitRow R i) := by
  have hr : Continuous (rowLength R i) := radius_continuous.comp (secondRow_continuous R i)
  have hi : Continuous (fun h => (rowLength R i h)⁻¹) := hr.inv₀ (fun h => (rowLength_pos R i h).ne')
  have hs := secondRow_continuous R i
  unfold unitRow scaleSignal
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    exact hi.mul ((continuous_apply j).comp hs.fst)
  · exact hi.mul hs.snd

theorem radius_scale (c : ℝ) (x : Signal n) : radius (scaleSignal c x) = |c| * radius x := by
  unfold radius scaleSignal
  have he : ((∑ j : Fin n, (c*x.1 j)^2) + (c*x.2)^2) = c^2*((∑ j, (x.1 j)^2)+x.2^2) := by
    simp_rw [mul_pow,← Finset.mul_sum]
    ring
  rw [he,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs]

theorem unitRow_unit (R : ℝ) (i : Fin n) (h : Fin n → ℝ) : radius (unitRow R i h) = 1 := by
  rw [unitRow,radius_scale,abs_of_pos (inv_pos.mpr (rowLength_pos R i h))]
  change (rowLength R i h)⁻¹ * rowLength R i h = 1
  exact inv_mul_cancel₀ (rowLength_pos R i h).ne'

theorem secondRow_amplitude (R : ℝ) (x : Signal n) (i : Fin n) :
    dotSignal (secondRow R i (readings R x).1) x = amplitude R x i := by
  have hmag : historyMag (readings R x).1 = magnitudes x := by
    funext j
    exact Real.sqrt_sq_eq_abs _
  unfold dotSignal secondRow amplitude
  rw [hmag]
  have he : (∑ j : Fin n, rowCoeff R i j (magnitudes x) * x.1 j) =
      x.1 i + scale n R * (∑ j : Fin n, if j=i then 0 else rowRatio (magnitudes x i) (magnitudes x j) * weight j * x.1 j) := by
    have hsing : (∑ j : Fin n, if j = i then x.1 j else 0) = x.1 i := by simp
    rw [Finset.mul_sum,← hsing]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · simp [rowCoeff,hj]
    · simp [rowCoeff,hj,Ne.symm hj] <;> ring
  rw [he]

theorem dot_scale (c : ℝ) (x y : Signal n) : dotSignal (scaleSignal c x) y = c*dotSignal x y := by
  unfold dotSignal scaleSignal
  simp_rw [mul_assoc,← Finset.mul_sum]
  ring

def normalizedReadings (R : ℝ) (x : Signal n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((readings R x).1, fun i => (dotSignal (unitRow R i (readings R x).1) x)^2)

def undoNormalization (R : ℝ) (h : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (h.1,fun i => h.2 i * (rowLength R i h.1)^2)

theorem undo_normalized (R : ℝ) (x : Signal n) : undoNormalization R (normalizedReadings R x) = readings R x := by
  refine Prod.ext rfl ?_
  funext i
  change (dotSignal (unitRow R i (readings R x).1) x)^2 * (rowLength R i (readings R x).1)^2 = (amplitude R x i)^2
  rw [unitRow,dot_scale,secondRow_amplitude]
  field_simp [(rowLength_pos R i (readings R x).1).ne']

theorem annular_normalized_upper (r R : ℝ) (hr : 0 ≤ r) (hR : r < R) :
    ∃ g : ((Fin n → ℝ) × (Fin n → ℝ)) → Signal n,
      ∀ x : Signal n, annulus r R x → annulus r R (g (normalizedReadings R x)) ∧ quotientError x (g (normalizedReadings R x)) ≤ (R-r)/2 := by
  refine ⟨fun h => decoder r R (undoNormalization R h),?_⟩
  intro x hx
  dsimp only
  rw [undo_normalized]
  exact annular_two_batch_upper r R hr hR x hx

#print axioms unitRow_continuous
#print axioms unitRow_unit
#print axioms annular_normalized_upper
end
end Nightfall.AnnularAdaptiveConstruction
