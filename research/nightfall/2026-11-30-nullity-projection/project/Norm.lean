import CharacterMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

namespace Nightfall.BinaryCharacterV1
open Finset Polynomial
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

section Scalar
def cubeMonomial (S : Finset I) (x : I → ℝ) : ℝ := ∏ i ∈ S, x i

/-- Multilinear interpolation in one coordinate. -/
theorem monomial_interpolate (S : Finset I) (x : I → ℝ) (i : I) :
    cubeMonomial S x =
      ((1+x i)/2) * cubeMonomial S (Function.update x i 1) +
      ((1-x i)/2) * cubeMonomial S (Function.update x i (-1)) := by
  classical
  by_cases hi : i ∈ S
  · have hprod (z : ℝ) :
        cubeMonomial S (Function.update x i z) = z * ∏ k ∈ S.erase i, x k := by
      unfold cubeMonomial
      rw [← Finset.mul_prod_erase (f := Function.update x i z) hi]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      exact Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
    rw [hprod,hprod]
    unfold cubeMonomial
    rw [← Finset.mul_prod_erase (f:=x) hi]
    ring
  · have he (z : ℝ) : cubeMonomial S (Function.update x i z) = cubeMonomial S x := by
      apply Finset.prod_congr rfl
      intro k hk
      apply Function.update_of_ne
      intro h
      exact hi (h ▸ hk)
    rw [he,he]
    ring

theorem evaluate_interpolate (p : Poly I ℝ) (x : I → ℝ) (i : I) :
    evaluate p x =
      ((1+x i)/2) * evaluate p (Function.update x i 1) +
      ((1-x i)/2) * evaluate p (Function.update x i (-1)) := by
  simp only [evaluate, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  change cubeMonomial S x * p S = _
  rw [monomial_interpolate S x i]
  simp only [cubeMonomial]
  ring

/-- A bounded multilinear polynomial is bounded on the whole real box.
The finite induction fixes one coordinate at an endpoint at a time. -/
theorem scalar_box_bound (p : Poly I ℝ) (B : ℝ)
    (hp : Bounded p B) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |evaluate p x| ≤ B := by
  classical
  have aux : ∀ U : Finset I, ∀ z : I → ℝ,
      (∀ i, |z i| ≤ 1) →
      (∀ i ∉ U, z i = 1 ∨ z i = -1) → |evaluate p z| ≤ B := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro z hz hout
      exact hp z (fun i => hout i (by simp))
    | @insert i U hi ih =>
      intro z hz hout
      have hu (t : ℝ) (ht : t=1 ∨ t= -1) :
          |evaluate p (Function.update z i t)| ≤ B := by
        apply ih
        · intro k
          by_cases hk : k=i
          · subst k; rcases ht with rfl|rfl <;> simp
          · simpa [Function.update_of_ne hk] using hz k
        · intro k hk
          by_cases hki : k=i
          · subst k; simpa using ht
          · rw [Function.update_of_ne hki]
            exact hout k (by simp [hki,hk])
      have hplus := hu 1 (Or.inl rfl)
      have hminus := hu (-1) (Or.inr rfl)
      have hzi := abs_le.mp (hz i)
      have h1 : 0 ≤ (1+z i)/2 := by linarith
      have h2 : 0 ≤ (1-z i)/2 := by linarith
      rw [evaluate_interpolate p z i]
      calc
        _ ≤ |(1+z i)/2 * evaluate p (Function.update z i 1)| +
            |(1-z i)/2 * evaluate p (Function.update z i (-1))| := abs_add_le _ _
        _ ≤ (1+z i)/2 * B + (1-z i)/2 * B := by
          simp only [abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
          exact add_le_add (mul_le_mul_of_nonneg_left hplus h1)
            (mul_le_mul_of_nonneg_left hminus h2)
        _ = B := by ring
  exact aux univ x hx (by simp)

def radial (p : Poly I ℝ) (w : I → ℝ) : ℝ[X] :=
  ∑ S : Finset I, C (p S * ∏ i ∈ S, (w i/2)) * X ^ S.card

theorem radial_eval (p : Poly I ℝ) (w : I → ℝ) (t : ℝ) :
    (radial p w).eval t = evaluate p (fun i => t*(w i/2)) := by
  simp only [radial, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, evaluate,
    Finset.prod_mul_distrib, Finset.prod_const, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem radial_degree (p : Poly I ℝ) (d : ℕ) (hp : Degree d p) (w : I → ℝ) :
    (radial p w).degree ≤ d := by
  apply (Polynomial.degree_le_iff_natDegree_le).2
  unfold radial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  by_cases h : S.card ≤ d
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans h
  · simp [hp S (Nat.lt_of_not_ge h)]

theorem cheb_two_ge_one (d : ℕ) : 1 ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 := by
  have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n:=d) (k:=0) (P:=1) (x:=2) (by norm_num) (by simp)
    (by intro x hx; norm_num)
  simpa using h

theorem cheb_scaled_positive (P : ℝ[X]) (d : ℕ) (B : ℝ) (hB : 0 < B)
    (hd : P.degree ≤ d) (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x| ≤ B) :
    |P.eval 2| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 * B := by
  let R := C B⁻¹ * P
  have hR : R.degree ≤ d := (Polynomial.degree_C_mul_le _ _).trans hd
  have hbnd : ∀ x ∈ Set.Icc (-1:ℝ) 1, |R.eval x| ≤ 1 := by
    intro x hx
    simp only [R,eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.mpr hB.le)).trans
      (by simp [ne_of_gt hB])
  have hplus := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n:=d) (k:=0) (P:=R) (x:=2) (by norm_num) hR hbnd
  have hminus := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n:=d) (k:=0) (P:=-R) (x:=2) (by norm_num)
    (by simpa using hR) (by intro x hx; simpa using hbnd x hx)
  have habs : |R.eval 2| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 := by
    apply abs_le.mpr
    simp only [Function.iterate_zero, id_eq, Polynomial.eval_neg] at hplus hminus
    exact ⟨by linarith,hplus⟩
  simp only [R,eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos hB] at habs
  have hh : B⁻¹ * |P.eval 2| = |P.eval 2| / B := by ring
  rw [hh] at habs
  exact (div_le_iff₀ hB).1 habs

theorem cheb_scaled (P : ℝ[X]) (d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hd : P.degree ≤ d) (h : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x| ≤ B) :
    |P.eval 2| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 * B := by
  rcases lt_or_eq_of_le hB with hp | he
  · exact cheb_scaled_positive P d B hp hd h
  · subst B
    by_contra! hbad
    simp only [mul_zero] at hbad
    let T := (Polynomial.Chebyshev.T ℝ d).eval 2
    have hT : 0 < T := lt_of_lt_of_le (by norm_num) (cheb_two_ge_one d)
    let b := |P.eval 2|/(2*T)
    have hb : 0 < b := div_pos hbad (by positivity)
    have hh := cheb_scaled_positive P d b hb hd (fun x hx => (h x hx).trans hb.le)
    change |P.eval 2| ≤ T * (|P.eval 2|/(2*T)) at hh
    have hx : T * (|P.eval 2|/(2*T)) = |P.eval 2|/2 := by field_simp; ring
    rw [hx] at hh
    linarith

theorem scalar_double_box_bound (p : Poly I ℝ) (d : ℕ) (B : ℝ)
    (hp : Degree d p) (hb : Bounded p B) (w : I → ℝ)
    (hw : ∀ i, |w i| ≤ 2) :
    |evaluate p w| ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg (evaluate p (fun _ => 1))).trans (hb _ (by intro i; simp))
  have h := cheb_scaled (radial p w) d B hB (radial_degree p d hp w) (by
    intro t ht
    rw [radial_eval]
    apply scalar_box_bound p B hb
    intro i
    rw [abs_mul,abs_div]
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hw' : |w i|/|2:ℝ| ≤ 1 := by norm_num; linarith [hw i]
    exact mul_le_one₀ ht' (abs_nonneg _) hw')
  rw [radial_eval] at h
  convert h using 2
  funext i
  ring
end Scalar

section Vector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalarization_eval (u : E) (p : Poly I E) (x : I → ℝ) :
    evaluate (fun S => inner ℝ u (p S)) x = inner ℝ u (evaluate p x) := by
  simp [evaluate, inner_sum, real_inner_smul_right, smul_eq_mul]

theorem scalarization_bounded (u : E) (hu : ‖u‖ ≤ 1) (p : Poly I E) (B : ℝ)
    (hb : Bounded p B) : Bounded (fun S => inner ℝ u (p S)) B := by
  intro x hx
  rw [scalarization_eval, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (by simpa using hb x hx))

/-- Real scalarization proves the same off-cube constant for Hilbert output.
Complex outputs can be realified before applying this lemma. -/
theorem hilbert_double_box_bound (p : Poly I E) (d : ℕ) (B : ℝ)
    (hp : Degree d p) (hb : Bounded p B) (w : I → ℝ)
    (hw : ∀ i, |w i| ≤ 2) :
    ‖evaluate p w‖ ≤ (Polynomial.Chebyshev.T ℝ d).eval 2 * B := by
  let z := evaluate p w
  by_cases hz : z=0
  · have hB : 0 ≤ B := (norm_nonneg (evaluate p (fun _ => 1))).trans (hb _ (by intro i; simp))
    change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg (le_trans (by norm_num) (cheb_two_ge_one d)) hB
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u := ‖z‖⁻¹ • z
    have hu : ‖u‖ ≤ 1 := by
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),ne_of_gt hn]
    have hdegree : Degree d (fun S => inner ℝ u (p S)) := by
      intro S hS
      rw [hp S hS,inner_zero_right]
    have h := scalar_double_box_bound (fun S => inner ℝ u (p S)) d B hdegree
      (scalarization_bounded u hu p B hb) w hw
    rw [scalarization_eval] at h
    change |inner ℝ u z| ≤ _ at h
    simp only [u,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
    have he : ‖z‖⁻¹ * ‖z‖^2 = ‖z‖ := by field_simp
    rw [he,abs_of_nonneg (norm_nonneg _)] at h
    exact h
end Vector

end
end Nightfall.BinaryCharacterV1
