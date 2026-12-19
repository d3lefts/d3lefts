import TraceEnumeration
import Mathlib.Algebra.Polynomial.Lifts

open scoped BigOperators
open Polynomial Algebra Module
namespace Nightfall.FiniteClassification

/-- The exact inequality checked by v0.4 suffices for the
complex-modulus bound; no approximate root finder is used. -/
theorem monic_relation_norm_le {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ)
    (z : ℂ) (hz : z^d + ∑ i : Fin d, (c i : ℂ)*z^i.val = 0)
    (B : ℝ) (hB : 0 < B)
    (hdom : (∑ i : Fin d, |(c i : ℝ)| * B^i.val) ≤ B^d) :
    ‖z‖ ≤ B := by
  by_contra! hbad
  let R := ‖z‖
  let t := R/B
  have hR : 0 < R := hB.trans hbad
  have ht : 1 < t := (lt_div_iff₀ hB).mpr (by simpa using hbad)
  have ht0 : 0 ≤ t := zero_le_one.trans ht.le
  have he (n : ℕ) : R^n = t^n*B^n := by
    rw [← mul_pow]
    congr 1
    exact (div_mul_cancel₀ R hB.ne').symm
  have hnorm : R^d ≤ ∑ i : Fin d, |(c i : ℝ)| * R^i.val := by
    have hh : z^d = -(∑ i : Fin d, (c i : ℂ)*z^i.val) := eq_neg_of_add_eq_zero_left hz
    have h₀ := norm_sum_le Finset.univ (fun i : Fin d => (c i : ℂ)*z^i.val)
    calc
      _ = ‖z^d‖ := (norm_pow z d).symm
      _ = ‖∑ i : Fin d, (c i : ℂ)*z^i.val‖ := by rw [hh,norm_neg]
      _ ≤ _ := by simpa [norm_mul,norm_pow,R] using h₀
  have htotal : (∑ i : Fin d, |(c i : ℝ)| * R^i.val) ≤ t^(d-1)*B^d := by
    calc
      _ ≤ ∑ i : Fin d, t^(d-1) * (|(c i : ℝ)| * B^i.val) := by
        apply Finset.sum_le_sum
        intro i _
        rw [he]
        calc
          _ = t^i.val * (|(c i : ℝ)| * B^i.val) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht.le (by omega)) (by positivity)
      _ = t^(d-1)*(∑ i : Fin d, |(c i : ℝ)| * B^i.val) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdom (pow_nonneg ht0 _)
  have hlt : t^(d-1)*B^d < t^d*B^d :=
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht (by omega)) (pow_pos hB _)
  exact (not_lt_of_ge hnorm) (htotal.trans_lt (by rwa [← he] at hlt))

theorem exists_integral_dominance_bound {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) :
    ∃ B : ℕ, 0 < B ∧ (∑ i : Fin d, |(c i : ℝ)| *(B:ℝ)^i.val) ≤ (B:ℝ)^d := by
  let B : ℕ := (∑ i : Fin d, (c i).natAbs) + 1
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by dsimp [B]; omega)
  refine ⟨B,by dsimp [B]; omega,?_⟩
  calc
    _ ≤ ∑ i : Fin d, |(c i : ℝ)| * (B:ℝ)^(d-1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (abs_nonneg _)
    _ = (∑ i : Fin d, |(c i : ℝ)|) * (B:ℝ)^(d-1) := (Finset.sum_mul _ _ _).symm
    _ ≤ (B:ℝ) * (B:ℝ)^(d-1) := by
      gcongr
      dsimp [B]
      push_cast
      have he : ∑ i : Fin d, |(c i : ℝ)| = ∑ i : Fin d, ((c i).natAbs : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [he]
      linarith
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hd]

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [DecidableEq K]

theorem generator_integral_from_monic_relation {d : ℕ} (c : Fin d → ℤ)
    (θ : K) (hθ : θ^d + ∑ i : Fin d, (c i : K)*θ^i.val = 0) : IsIntegral ℤ θ := by
  let f : ℤ[X] := X^d + ∑ i : Fin d, Polynomial.C (c i) * X^i.val
  refine ⟨f, Polynomial.monic_X_pow_add ?_, ?_⟩
  · exact degree_sum_fin_lt _
  · change Polynomial.eval₂RingHom (Int.castRingHom K) θ f = 0
    dsimp only [f]
    rw [map_add, map_sum]
    simpa only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] using hθ

/-- The power-basis trace-coordinate box used by the exact prototype is
complete for Q-th roots. The power basis certifies the advertised degree. -/
theorem powerBasis_traceRoots_complete (b : PowerBasis ℚ K)
    (c : Fin b.dim → ℤ)
    (hθ : b.gen ^ b.dim + ∑ i : Fin b.dim, (c i : K)*b.gen^i.val = 0)
    (B : ℕ) (hB : 0 < B)
    (hdom : (∑ i : Fin b.dim, |(c i : ℝ)| *(B:ℝ)^i.val) ≤ (B:ℝ)^b.dim)
    (Q : ℕ) (hQ : 0 < Q) (z : K) :
    z ∈ traceRoots b.basis (fun i => (b.dim:ℤ)*(B:ℤ)^i.val) Q ↔ z^Q = 1 := by
  have hI := generator_integral_from_monic_relation c b.gen hθ
  have hh (σ : K →ₐ[ℚ] ℂ) : ‖σ b.gen‖ ≤ (B:ℝ) := by
    apply monic_relation_norm_le b.dim_pos c _ _ B (by exact_mod_cast hB) hdom
    have hh := congrArg σ hθ
    simpa only [map_add,map_sum,map_mul,map_pow,map_zero,map_intCast] using hh
  apply mem_traceRoots_iff b.basis _ _ _ Q hQ z
  · intro i
    rw [b.basis_eq_pow]
    exact hI.pow _
  · intro i σ
    rw [b.basis_eq_pow,map_pow,norm_pow, PowerBasis.finrank, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_natCast]
    gcongr
    exact hh σ

#print axioms exists_integral_dominance_bound
#print axioms powerBasis_traceRoots_complete
end Nightfall.FiniteClassification
