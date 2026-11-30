import TC31Growth

/-! Direct statement-completion bridges for the TC31 manuscript. No new
axioms, compiler changes, or proof-search placeholders. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TensorCharacterV12.Wave6
open Nightfall.TensorCharacterV21 (Binary risk)
noncomputable section

variable {I P : Type*} [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P]

/-- The projection estimate for every nonnegative ambient bound, including
zero. The zero case follows from the already-proved positive-bound estimate
by testing a smaller positive bound; no Fourier uniqueness premise. -/
theorem projection_norm_all_bounds (a : I → P → Binary) (d : ℕ)
    (p : Coeff I) (hp : Degree p d) (M : ℝ) (hM : 0 ≤ M)
    (hb : Bounded p M) :
    Bounded (filterProjection a d p) (W31 d * M) := by
  by_cases hm : 0 < M
  · simpa only [W31] using concrete_projection_norm a d d p M hm hp hb
  · have hz : M = 0 := le_antisymm (le_of_not_gt hm) hM
    subst M
    intro x
    rw [mul_zero]
    by_contra! h
    have hW : 0 < W31 d := lt_of_lt_of_le (by norm_num) (W31_ge_one d)
    let t : ℝ := |ambientEval x (filterProjection a d p)| / (2 * W31 d)
    have ht : 0 < t := div_pos h (mul_pos (by norm_num) hW)
    have hp' : Bounded p t := fun y => (hb y).trans ht.le
    have hh : Bounded (filterProjection a d p) (W31 d * t) := by
      simpa only [W31] using concrete_projection_norm a d d p t ht hp hp'
    have he : W31 d * t = |ambientEval x (filterProjection a d p)| / 2 := by
      dsimp [t]
      field_simp [ne_of_gt hW] <;> ring
    have hx := hh x
    rw [he] at hx
    linarith

/-- The image on the degree-d domain is exactly the degree-d primitive
subspace, not merely contained in it. Linearity is built into filterProjection. -/
theorem projection_image_iff (a : I → P → Binary) (d : ℕ) (q : Coeff I) :
    (∃ p : Coeff I, Degree p d ∧ filterProjection a d p = q) ↔
      Degree q d ∧ PrimitiveCoeffs a q := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨projection_degree a d d p hp, actual_projection_primitive a d p hp⟩
  · rintro ⟨hq, hprim⟩
    exact ⟨q, hq, projection_fixed a d q hprim⟩

/-- Degree-zero approximation is a zero-query exact estimator under every
law, including laws outside the code. -/
theorem degree_zero_shift_exact (p : Coeff I) (hp : Degree p 0)
    (hb : ∀ x : I → Bool, 0 ≤ ambientEval x p ∧ ambientEval x p ≤ 1)
    (nu : (I → Bool) → ℝ) :
    ∃ F : (I → Bool) → ℝ,
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧
      (∀ x y, F x = F y) ∧
      risk nu (fun x => ambientEval x p) F = 0 := by
  refine ⟨fun _ => p ∅, ?_, fun _ _ => rfl, ?_⟩
  · intro x
    simpa only [degree_zero_constant p hp x] using hb x
  · simp [risk, degree_zero_constant p hp]

end
end Nightfall.TC31

#print axioms Nightfall.TC31.projection_norm_all_bounds
#print axioms Nightfall.TC31.projection_image_iff
#print axioms Nightfall.TC31.degree_zero_shift_exact
