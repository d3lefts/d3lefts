import Norm

namespace Nightfall.BinaryCharacterV1
open Finset Polynomial
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def applyLayer {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : I → V) (j : ℕ) (p : Poly I E) : Poly I E :=
  fun R => ∑ S, layer a j S R • p S

theorem project_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : I → V) (j : ℕ) (p : Poly I E) :
    project a (j+1) p = project a j (applyLayer a (j+1) p) := by
  funext R
  simp only [project,projectionKernel,compose,applyLayer,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_comm]

theorem project_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : I → V) (p : Poly I E) : project a 0 p = p := by
  funext R; simp [project,projectionKernel,identityKernel]

theorem layer_degree {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : I → V) (j d : ℕ) (p : Poly I E) (hp : Degree d p) :
    Degree d (applyLayer a j p) := by
  intro R hR
  unfold applyLayer
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : S.card ≤ d
  · have hn : R ∉ retained a S := by
      intro hr
      have h := Finset.card_le_card ((mem_retained a S R).1 hr).1
      omega
    rw [layer_zero_outside a j S R hn,zero_smul]
  · rw [hp S (Nat.lt_of_not_ge hs),smul_zero]

theorem layer_monomial_eval (a : I → V) (j : ℕ) (S : Finset I) (x : I → ℝ) :
    (∑ R, layer a j S R * cubeMonomial R x) =
      cubeMonomial S x +
      ((∑ R ∈ retained a S, cubeMonomial R x) -
      (multiplicity a S : ℝ)*cubeMonomial S x) / ((2 : ℝ)^j-1) := by
  classical
  simp only [layer,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,← Finset.sum_div,
    H,sub_mul,Finset.sum_sub_distrib]
  simp [identityKernel,← Finset.sum_filter]

def additiveAverage (a : I → V) (p : Poly I ℝ) (x : I → ℝ) : ℝ :=
  average (fun s => evaluate p (fun i => x i + source a s i))

def multiplicativeAverage (a : I → V) (p : Poly I ℝ) (x : I → ℝ) : ℝ :=
  average (fun s => evaluate p (fun i => x i * (1+source a s i)))

theorem additiveAverage_expand (a : I → V) (p : Poly I ℝ) (x : I → ℝ) :
    additiveAverage a p x = ∑ S, (∑ R ∈ retained a S,cubeMonomial R x)*p S := by
  classical
  unfold additiveAverage evaluate
  simp only [smul_eq_mul]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [mul_comm _ (p S)]
  rw [average_mul,additive_average_monomial]
  unfold cubeMonomial
  ring

theorem multiplicativeAverage_expand (a : I → V) (p : Poly I ℝ) (x : I → ℝ) :
    multiplicativeAverage a p x = ∑ S, (multiplicity a S : ℝ)*cubeMonomial S x*p S := by
  classical
  unfold multiplicativeAverage evaluate
  simp only [smul_eq_mul]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [mul_comm _ (p S)]
  rw [average_mul,multiplicative_average_monomial]
  unfold cubeMonomial
  ring

/-- The actual coefficient layer equals I+(A-D)/(2^j-1) on every
real evaluation, including off-cube points. -/
theorem layer_eval (a : I → V) (j : ℕ) (p : Poly I ℝ) (x : I → ℝ) :
    evaluate (applyLayer a j p) x = evaluate p x +
      (additiveAverage a p x-multiplicativeAverage a p x)/((2:ℝ)^j-1) := by
  classical
  simp only [evaluate,applyLayer,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm,additiveAverage_expand,multiplicativeAverage_expand]
  have he (S : Finset I) :
      (∑ R : Finset I,(∏ i ∈ R,x i)*(layer a j S R*p S)) =
        (∑ R : Finset I,layer a j S R*cubeMonomial R x)*p S := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro R _
    unfold cubeMonomial
    ring
  simp_rw [he,layer_monomial_eval,add_mul,div_mul_eq_mul_div,sub_mul,
    Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib]
  rfl

theorem average_abs_bound (f : Secret V → ℝ) (B : ℝ) (h : ∀ s, |f s| ≤ B) :
    |average f| ≤ B := by
  unfold average
  have hc := secret_card_pos (V:=V)
  rw [abs_div,abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∑ s, |f s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Secret V, B := Finset.sum_le_sum (fun _ _ => h _)
    _ = _ := by simp [mul_comm]

theorem scalar_layer_bound (a : I → V) (j d : ℕ) (hj : 0 < j)
    (p : Poly I ℝ) (B : ℝ) (hp : Degree d p) (hb : Bounded p B) :
    Bounded (applyLayer a j p)
      ((1+2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^j-1))*B) := by
  intro x hx
  have ha : |additiveAverage a p x| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2*B := by
    apply average_abs_bound
    intro s
    apply scalar_double_box_bound p d B hp hb
    intro i
    rcases hx i with h|h <;> rcases source_sign a s i with k|k <;> simp [h,k]
  have hD : |multiplicativeAverage a p x| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2*B := by
    apply average_abs_bound
    intro s
    apply scalar_double_box_bound p d B hp hb
    intro i
    rcases hx i with h|h <;> rcases source_sign a s i with k|k <;> simp [h,k]
  have hd := pow_den_pos j hj
  rw [Real.norm_eq_abs,layer_eval]
  calc
    _ ≤ |evaluate p x| +
        |(additiveAverage a p x-multiplicativeAverage a p x)/((2:ℝ)^j-1)| := abs_add_le _ _
    _ ≤ B + (2*(Polynomial.Chebyshev.T ℝ d).eval 2*B)/((2:ℝ)^j-1) := by
      apply add_le_add (hb x hx)
      rw [abs_div,abs_of_pos hd]
      apply div_le_div_of_nonneg_right _ hd.le
      exact (abs_sub _ _).trans (by linarith)
    _ = _ := by ring

def partialW (d j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, (1+2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^(k+1)-1))

theorem scalar_projection_bound_partial (a : I → V) (d j : ℕ)
    (p : Poly I ℝ) (B : ℝ) (hp : Degree d p) (hb : Bounded p B) :
    Bounded (project a j p) (partialW d j * B) := by
  induction j generalizing p B with
  | zero => simpa [project_zero,partialW] using hb
  | succ j ih =>
    rw [project_succ]
    have hs := ih (applyLayer a (j+1) p)
      ((1+2*(Polynomial.Chebyshev.T ℝ d).eval 2/((2:ℝ)^(j+1)-1))*B)
      (layer_degree a (j+1) d p hp) (scalar_layer_bound a (j+1) d (Nat.succ_pos _) p B hp hb)
    simpa [partialW,Finset.prod_range_succ,mul_assoc] using hs

theorem scalar_projection_bound (a : I → V) (d : ℕ)
    (p : Poly I ℝ) (B : ℝ) (hp : Degree d p) (hb : Bounded p B) :
    Bounded (project a d p) (W d * B) :=
  scalar_projection_bound_partial a d d p B hp hb

theorem W_nonneg (d : ℕ) : 0 ≤ W d := by
  unfold W
  apply Finset.prod_nonneg
  intro j _
  have hp := pow_den_pos (j+1) (Nat.succ_pos _)
  have hT := cheb_two_ge_one d
  positivity

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalarization_project (a : I → V) (d : ℕ) (u : E) (p : Poly I E) :
    (fun S => inner ℝ u (project a d p S)) =
      project a d (fun S => inner ℝ u (p S)) := by
  funext S
  simp [project,inner_sum,real_inner_smul_right,smul_eq_mul]

theorem hilbert_projection_bound (a : I → V) (d : ℕ) (p : Poly I E) (B : ℝ)
    (hp : Degree d p) (hb : Bounded p B) : Bounded (project a d p) (W d*B) := by
  intro x hx
  let z := evaluate (project a d p) x
  by_cases hz : z=0
  · have hB : 0 ≤ B := (norm_nonneg (evaluate p x)).trans (hb x hx)
    change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg (W_nonneg d) hB
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : ‖u‖ ≤ 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),ne_of_gt hn]
    have hd : Degree d (fun S => inner ℝ u (p S)) := by
      intro S hS; rw [hp S hS,inner_zero_right]
    have h := scalar_projection_bound a d (fun S => inner ℝ u (p S)) B hd
      (scalarization_bounded u hu p B hb) x hx
    rw [← scalarization_project,scalarization_eval,Real.norm_eq_abs] at h
    change |inner ℝ u z| ≤ _ at h
    simp only [u,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    have he : ‖z‖⁻¹*‖z‖^2=‖z‖ := by field_simp
    rw [he,abs_of_nonneg (norm_nonneg _)] at h
    exact h
end Hilbert

/-- Main projection endpoint for the frozen source model.
This source is awaiting elaboration and peer review. -/
theorem universal_projection (a : I → V) (d : ℕ) : ProjectionClaim a d := by
  refine ⟨?_,?_⟩
  · intro S hS
    exact projection_row a d S ((nullity_le_card a S).trans hS)
  · intro E _ _ p hp
    exact ⟨project_degree a d p hp,project_primitive a d p hp,
      project_idempotent a d p hp,project_preserves_source a d p hp,
      fun B hb => hilbert_projection_bound a d p B hp hb⟩

end
end Nightfall.BinaryCharacterV1
