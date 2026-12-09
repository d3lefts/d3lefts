import GESlowLeakRootGapLinearVariance

namespace Nightfall.GEv6.HeatBath
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def qInner (a v : I → ℝ) : ℝ := ∑ i,a i*v i

def qBilinear (H : I → I → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i,u i*qInner (H i) v

private theorem q_bilinear_sub_left (H : I → I → ℝ) (u v w : I → ℝ) :
    qBilinear H (fun i => u i-v i) w = qBilinear H u w-qBilinear H v w := by
  simp only [qBilinear,sub_mul,Finset.sum_sub_distrib]

private theorem q_inner_sub_right (a u v : I → ℝ) :
    qInner a (fun i => u i-v i) = qInner a u-qInner a v := by
  simp only [qInner,mul_sub,Finset.sum_sub_distrib]

private theorem q_bilinear_sub_right (H : I → I → ℝ) (u v w : I → ℝ) :
    qBilinear H u (fun i => v i-w i) = qBilinear H u v-qBilinear H u w := by
  simp only [qBilinear,q_inner_sub_right,mul_sub,Finset.sum_sub_distrib]

theorem q_bilinear_symm (H : I → I → ℝ) (hH : ∀ i j,H i j=H j i)
    (u v : I → ℝ) : qBilinear H u v=qBilinear H v u := by
  unfold qBilinear qInner
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hH j i]
  ring

def centeredVector (m : I → ℝ) (x : I → Bool) (i : I) : ℝ :=
  spin (x i)-m i

def sourceQuadraticForm (c : ℝ) (a : I → ℝ) (H : I → I → ℝ) (m : I → ℝ)
    (x : I → Bool) : ℝ :=
  let v := centeredVector m x
  c + qInner a v + qBilinear H v v/2

private theorem centered_vector_section_delta (m : I → ℝ) (i j : I) (z : Frozen i) :
    centeredVector m (fill i z true) j-centeredVector m (fill i z false) j =
      if j=i then 2 else 0 := by
  by_cases h : j=i
  · subst j
    simp [centeredVector,spin] <;> ring
  · simp [centeredVector,fill,Function.update_of_ne h,h]

private theorem q_inner_delta (a : I → ℝ) (i : I) :
    qInner a (fun j => if j=i then 2 else 0) = 2*a i := by
  unfold qInner
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · intro h
    exact (h (mem_univ i)).elim

private theorem q_bilinear_left_delta (H : I → I → ℝ) (i : I) (v : I → ℝ) :
    qBilinear H (fun j => if j=i then 2 else 0) v = 2*qInner (H i) v := by
  unfold qBilinear
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact (h (mem_univ i)).elim

private theorem q_inner_section_unchanged (H : I → I → ℝ) (hdiag : ∀ i,H i i=0)
    (m : I → ℝ) (i : I) (x : I → Bool) (b : Bool) :
    qInner (H i) (centeredVector m (fill i (freeze i x) b)) =
      qInner (H i) (centeredVector m x) := by
  unfold qInner
  apply sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j
    simp [hdiag]
  · simp [centeredVector,freeze,fill,Function.update_of_ne h]

/-- The exact single-coordinate section derivative of the centered
symmetric quadratic is its centered affine row, times two. -/
theorem source_quadratic_form_section_slope (c : ℝ) (a : I → ℝ) (H : I → I → ℝ)
    (hH : ∀ i j,H i j=H j i) (hdiag : ∀ i,H i i=0)
    (m : I → ℝ) (i : I) (x : I → Bool) :
    sourceQuadraticForm c a H m (fill i (freeze i x) true) -
      sourceQuadraticForm c a H m (fill i (freeze i x) false) =
      2*(a i+qInner (H i) (centeredVector m x)) := by
  let u := centeredVector m (fill i (freeze i x) true)
  let v := centeredVector m (fill i (freeze i x) false)
  let Δ : I → ℝ := fun j => if j=i then 2 else 0
  have hz : (fun j => u j-v j)=Δ := funext fun j => centered_vector_section_delta m i j (freeze i x)
  have hl : qInner a u-qInner a v = 2*a i := by
    rw [← q_inner_sub_right,hz,q_inner_delta]
  have hb : qBilinear H u u - qBilinear H v v =
      qBilinear H Δ u + qBilinear H Δ v := by
    rw [← hz,q_bilinear_sub_left,q_bilinear_symm H hH (fun j => u j-v j) v,
      q_bilinear_sub_right]
    ring
  rw [q_bilinear_left_delta,q_bilinear_left_delta] at hb
  have hu : qInner (H i) u=qInner (H i) (centeredVector m x) :=
    q_inner_section_unchanged H hdiag m i x true
  have hv : qInner (H i) v=qInner (H i) (centeredVector m x) :=
    q_inner_section_unchanged H hdiag m i x false
  rw [hu,hv] at hb
  change (c+qInner a u+qBilinear H u u/2) -
    (c+qInner a v+qBilinear H v v/2)=_
  linarith

end
end Nightfall.GEv6.HeatBath
