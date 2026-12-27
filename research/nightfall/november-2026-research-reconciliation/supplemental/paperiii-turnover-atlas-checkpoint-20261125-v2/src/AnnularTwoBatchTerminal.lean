import AnnularRowContinuity
import Mathlib.Analysis.Real.Sqrt

namespace Nightfall.AnnularAdaptiveConstruction
open Finset
noncomputable section
open Classical
variable {n : ℕ}
abbrev Signal (n : ℕ) := (Fin n → ℝ) × ℝ

def magnitudes (x : Signal n) : Fin n → ℝ := fun j => |x.1 j|
def radius (x : Signal n) : ℝ := Real.sqrt ((∑ j, (x.1 j)^2) + x.2^2)
def amplitude (R : ℝ) (x : Signal n) (i : Fin n) : ℝ :=
  x.1 i + scale n R * (∑ j : Fin n, if j = i then 0 else
    rowRatio (magnitudes x i) (magnitudes x j) * weight j * x.1 j) +
    scale n R * (magnitudes x i)^2/(4*R)*x.2

def readings (R : ℝ) (x : Signal n) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => (x.1 i)^2, fun i => (amplitude R x i)^2)

def negSignal (x : Signal n) : Signal n := (fun j => -x.1 j, -x.2)

theorem mag_neg (x : Signal n) : magnitudes (negSignal x) = magnitudes x := by
  funext j; simp [magnitudes,negSignal]

theorem amplitude_neg (R : ℝ) (x : Signal n) (i : Fin n) :
    amplitude R (negSignal x) i = -amplitude R x i := by
  unfold amplitude
  rw [mag_neg]
  dsimp [negSignal]
  have hs : (∑ j : Fin n, if j=i then 0 else rowRatio (magnitudes x i) (magnitudes x j) * weight j * -x.1 j) =
      -(∑ j : Fin n, if j=i then 0 else rowRatio (magnitudes x i) (magnitudes x j) * weight j * x.1 j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  rw [hs]; ring

theorem readings_neg (R : ℝ) (x : Signal n) : readings R (negSignal x) = readings R x := by
  apply Prod.ext
  · funext i; simp [readings,negSignal]
  · funext i; simp [readings,amplitude_neg]

theorem radius_neg (x : Signal n) : radius (negSignal x) = radius x := by simp [radius,negSignal]

theorem negSignal_neg (x : Signal n) : negSignal (negSignal x) = x := by
  apply Prod.ext <;> simp [negSignal]

theorem coord_le_radius (x : Signal n) (i : Fin n) : |x.1 i| ≤ radius x := by
  have h : (x.1 i)^2 ≤ (∑ j, (x.1 j)^2) := Finset.single_le_sum (f := fun j => (x.1 j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold radius
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h.trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem last_le_radius (x : Signal n) : |x.2| ≤ radius x := by
  unfold radius
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _))

def digit (x : Signal n) (i j : Fin n) : ℤ :=
  if j=i then 0 else if x.1 j = 0 then 0 else if 0 < x.1 j then 1 else -1

theorem digit_bounds (x : Signal n) (i j : Fin n) : -1 ≤ digit x i j ∧ digit x i j ≤ 1 := by
  unfold digit; split_ifs <;> omega

theorem digit_mul_mag (x : Signal n) (i j : Fin n) (h : j ≠ i) :
    (digit x i j : ℝ)*magnitudes x j = x.1 j := by
  unfold digit magnitudes
  rw [if_neg h]
  split_ifs with h0 hp
  · simp [h0]
  · simp [abs_of_pos hp]
  · push_cast
    rw [abs_of_nonpos (le_of_not_gt hp)]
    ring

theorem amplitude_eq_response (R : ℝ) (x : Signal n) (i : Fin n) (hi : 0 ≤ x.1 i) :
    amplitude R x i = response R (magnitudes x) i (digit x i) x.2 := by
  unfold amplitude response
  have hmi : magnitudes x i = x.1 i := abs_of_nonneg hi
  rw [hmi]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · simp [h]
  · rw [if_neg h,if_neg h, ← digit_mul_mag x i j h] 
    ring

/-- At a positive anchor oriented in the same direction, equal actual
second-batch squares imply equality of the entire signal. -/
theorem oriented_injective (R : ℝ) (hR : 0 < R) (x y : Signal n) (i : Fin n)
    (hx : radius x ≤ R) (hy : radius y ≤ R)
    (hm : magnitudes x = magnitudes y) (hxi : 0 < x.1 i) (hyi : 0 < y.1 i)
    (hmin : ∀ j, 0 < magnitudes x j → magnitudes x i ≤ magnitudes x j)
    (he : readings R x = readings R y) : x = y := by
  have hsq := congrFun (congrArg Prod.snd he) i
  change (amplitude R x i)^2 = (amplitude R y i)^2 at hsq
  rw [amplitude_eq_response R x i hxi.le, amplitude_eq_response R y i hyi.le, ← hm] at hsq
  have hmi : 0 < magnitudes x i := abs_pos.mpr hxi.ne'
  have hz : ∀ j, magnitudes x j = 0 → digit x i j = 0 := by
    intro j hj
    have hxj : x.1 j = 0 := abs_eq_zero.mp hj
    simp [digit,hxj]
  have hz' : ∀ j, magnitudes x j = 0 → digit y i j = 0 := by
    intro j hj
    have hyj : y.1 j = 0 := abs_eq_zero.mp (by change magnitudes y j = 0; rw [← hm]; exact hj)
    simp [digit,hyj]
  obtain ⟨hd,ht⟩ := squared_response_injective R (magnitudes x) i (digit x i) (digit y i) x.2 y.2
    hR hmi ((coord_le_radius x i).trans hx) (fun j => abs_nonneg _) hmin hz hz'
    (by simp [digit]) (by simp [digit]) (digit_bounds x i) (digit_bounds y i)
    (abs_le.mp ((last_le_radius x).trans hx)) (abs_le.mp ((last_le_radius y).trans hy)) hsq
  apply Prod.ext _ ht
  funext j
  by_cases hj : j=i
  · subst j
    have h := congrFun hm i
    simpa [magnitudes,abs_of_pos hxi,abs_of_pos hyi] using h
  · rw [← digit_mul_mag x i j hj, ← digit_mul_mag y i j hj, hd, hm]

def orient (x : Signal n) (i : Fin n) : Signal n := if 0 ≤ x.1 i then x else negSignal x

theorem orient_magnitudes (x : Signal n) (i : Fin n) : magnitudes (orient x i) = magnitudes x := by
  unfold orient; split_ifs <;> simp [mag_neg]

theorem orient_radius (x : Signal n) (i : Fin n) : radius (orient x i) = radius x := by
  unfold orient; split_ifs <;> simp [radius_neg]

theorem orient_readings (R : ℝ) (x : Signal n) (i : Fin n) : readings R (orient x i) = readings R x := by
  unfold orient; split_ifs <;> simp [readings_neg]

theorem orient_pos (x : Signal n) (i : Fin n) (h : 0 < magnitudes x i) : 0 < (orient x i).1 i := by
  unfold orient
  split_ifs with h0
  · change 0 < |x.1 i| at h
    rwa [abs_of_nonneg h0] at h
  · exact neg_pos.mpr (lt_of_not_ge h0)

theorem eq_of_orient_eq (x y : Signal n) (i : Fin n) (h : orient x i = orient y i) : x = y ∨ x = negSignal y := by
  unfold orient at h
  split_ifs at h with hx hy hy
  · exact Or.inl h
  · exact Or.inr h
  · right
    simpa [negSignal_neg] using congrArg negSignal h
  · left
    simpa [negSignal_neg] using congrArg negSignal h

theorem magnitudes_of_readings (R : ℝ) (x y : Signal n) (h : readings R x = readings R y) : magnitudes x = magnitudes y := by
  funext j
  have hs := congrFun (congrArg Prod.fst h) j
  change (x.1 j)^2 = (y.1 j)^2 at hs
  unfold magnitudes
  simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hs

/-- The actual 2d squared-reading map is globally injective modulo sign
on its off-axis fibers in the radius-R ball. No decoding assumptions. -/
theorem off_axis_injective (R : ℝ) (hR : 0 < R) (x y : Signal n) (hx : radius x ≤ R) (hy : radius y ≤ R)
    (h : readings R x = readings R y) (hoff : ∃ j, x.1 j ≠ 0) : x = y ∨ x = negSignal y := by
  have hm := magnitudes_of_readings R x y h
  let I := (Finset.univ : Finset (Fin n)).filter fun i => 0 < magnitudes x i
  have hI : I.Nonempty := by
    obtain ⟨j,hj⟩ := hoff
    exact ⟨j,by simp [I,magnitudes,hj]⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image I (magnitudes x) hI
  have hpos : 0 < magnitudes x i := (Finset.mem_filter.mp hi).2
  have hpos' : 0 < magnitudes y i := hm ▸ hpos
  apply eq_of_orient_eq x y i
  apply oriented_injective R hR _ _ i
  · rwa [orient_radius]
  · rwa [orient_radius]
  · simpa [orient_magnitudes] using hm
  · exact orient_pos x i hpos
  · exact orient_pos y i hpos'
  · intro j hj
    rw [orient_magnitudes] at hj ⊢
    exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  · simpa [orient_readings] using h

#print axioms off_axis_injective
end
end Nightfall.AnnularAdaptiveConstruction
