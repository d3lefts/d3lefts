import AnnularTwoBatchTerminal

namespace Nightfall.AnnularAdaptiveConstruction
open Finset
noncomputable section
open Classical
variable {n : ℕ}

def axis (t : ℝ) : Signal n := (fun _ => 0,t)
def subSignal (x y : Signal n) : Signal n := (fun i => x.1 i - y.1 i,x.2-y.2)
def quotientError (x y : Signal n) : ℝ := min (radius (subSignal x y)) (radius (subSignal x (negSignal y)))
def annulus (r R : ℝ) (x : Signal n) : Prop := r ≤ radius x ∧ radius x ≤ R

theorem radius_axis (t : ℝ) : radius (axis (n:=n) t) = |t| := by simp [radius,axis,Real.sqrt_sq_eq_abs]

theorem quotientError_eq_zero (x y : Signal n) (h : x = y ∨ x = negSignal y) : quotientError x y = 0 := by
  unfold quotientError
  have hp : 0 ≤ radius (subSignal x y) := Real.sqrt_nonneg _
  have hn : 0 ≤ radius (subSignal x (negSignal y)) := Real.sqrt_nonneg _
  rcases h with h|h
  · have h0 : radius (subSignal x y) = 0 := by subst x; simp [radius,subSignal]
    rw [h0,min_eq_left hn]
  · have h0 : radius (subSignal x (negSignal y)) = 0 := by rw [h]; simp [radius,subSignal]
    rw [h0,min_eq_right hp]

theorem axis_error (r R t : ℝ) (hr : 0 ≤ r) (hR : r ≤ R) (ht : r ≤ |t| ∧ |t| ≤ R) :
    quotientError (axis (n:=n) t) (axis ((r+R)/2)) ≤ (R-r)/2 := by
  have hmid : abs (abs t - (r+R)/2) ≤ (R-r)/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold quotientError
  by_cases h : 0 ≤ t
  · apply (min_le_left _ _).trans
    simpa [subSignal,axis,radius,Real.sqrt_sq_eq_abs,abs_of_nonneg h] using hmid
  · apply (min_le_right _ _).trans
    rw [abs_of_nonpos (le_of_not_ge h)] at hmid
    have he : radius (subSignal (axis (n:=n) t) (negSignal (axis ((r+R)/2)))) = |t + (r+R)/2| := by
      simp [subSignal,axis,negSignal,radius,Real.sqrt_sq_eq_abs,sub_neg_eq_add]
    rw [he]
    have hh : -t - (r+R)/2 = -(t+(r+R)/2) := by ring
    rwa [hh,abs_neg] at hmid

theorem zero_prefix_is_axis (x : Signal n) (h : ¬ ∃ j, x.1 j ≠ 0) : x = axis x.2 := by
  refine Prod.ext ?_ rfl
  funext j
  by_contra hj
  exact h ⟨j,hj⟩

theorem axis_readings (R t : ℝ) : readings R (axis (n:=n) t) = (0,0) := by
  apply Prod.ext
  · funext i; simp [readings,axis]
  · funext i; simp [readings,amplitude,axis,magnitudes]

def decoder (r R : ℝ) (h : (Fin n → ℝ) × (Fin n → ℝ)) : Signal n :=
  if ∃ j, h.1 j ≠ 0 then
    if h' : ∃ x : Signal n, annulus r R x ∧ readings R x = h then Classical.choose h' else axis ((r+R)/2)
  else axis ((r+R)/2)

/-- Unconditional attaining decoder for the published two-batch design.
All off-axis sign classes are recovered exactly, and the axis fiber is
returned at the midpoint radius. Outputs stay inside the annulus. -/
theorem annular_two_batch_upper (r R : ℝ) (hr : 0 ≤ r) (hR : r < R) :
    ∀ x : Signal n, annulus r R x →
      annulus r R (decoder r R (readings R x)) ∧
      quotientError x (decoder r R (readings R x)) ≤ (R-r)/2 := by
  intro x hx
  have hRp : 0 < R := hr.trans_lt hR
  have hmid : annulus r R (axis (n:=n) ((r+R)/2)) := by
    unfold annulus
    rw [radius_axis,abs_of_nonneg (by linarith)]
    constructor <;> linarith
  by_cases hoff : ∃ j, x.1 j ≠ 0
  · have hnon : ∃ j, (readings R x).1 j ≠ 0 := by
      obtain ⟨j,hj⟩ := hoff
      exact ⟨j,by simp [readings,hj]⟩
    have hex : ∃ y : Signal n, annulus r R y ∧ readings R y = readings R x := ⟨x,hx,rfl⟩
    unfold decoder
    rw [if_pos hnon,dif_pos hex]
    have hs := Classical.choose_spec hex
    refine ⟨hs.1,?_⟩
    have he := off_axis_injective R hRp x (Classical.choose hex) hx.2 hs.1.2 hs.2.symm hoff
    rw [quotientError_eq_zero _ _ he]
    linarith
  · have haxis := zero_prefix_is_axis x hoff
    rw [haxis] at hx ⊢
    rw [axis_readings]
    have hz : ¬ ∃ j : Fin n, (0 : Fin n → ℝ) j ≠ 0 := by simp
    unfold decoder
    rw [if_neg hz]
    refine ⟨hmid, axis_error r R _ hr hR.le ?_⟩
    simpa [annulus,radius_axis] using hx

#print axioms annular_two_batch_upper
end
end Nightfall.AnnularAdaptiveConstruction
