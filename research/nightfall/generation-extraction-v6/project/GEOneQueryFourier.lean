import GEHarmonic
import T2UniformParseval

/-! Section 4.1. Exact finite binary-character variance bridge.
The centered acceptance operator's row-energy condition is the physical
effect bridge; no approximation is made in the Fourier conversion. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translateEquiv (a : G) : G ≃ G where
  toFun := fun d => a+d
  invFun := fun b => b-a
  left_inv := by intro x; simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  right_inv := by intro x; simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

noncomputable def centeredAcceptance (p : G → ℝ) (K : G → G → ℂ)
    (s : AddChar G ℂ) : ℝ :=
  ∑ a, ∑ b, (((Real.sqrt (p a*p b) : ℂ)*K a b).re) * sign s (a+b)

theorem one_query_fourier_expansion (h₂ : ∀ x : G, x+x=0)
    (p : G → ℝ) (K : G → G → ℂ) (s : AddChar G ℂ) :
    centeredAcceptance p K s =
      polynomial Finset.univ (fun d => (harmonicCoeff p translateEquiv K d).re) s := by
  classical
  unfold centeredAcceptance
  have ha (a : G) :
      (∑ b, (((Real.sqrt (p a*p b) : ℂ)*K a b).re)*sign s (a+b)) =
        ∑ d, (((Real.sqrt (p a*p (a+d)) : ℂ)*K a (a+d)).re)*sign s d := by
    have h := Equiv.sum_comp (translateEquiv a)
      (fun b => (((Real.sqrt (p a*p b) : ℂ)*K a b).re)*sign s (a+b))
    symm
    simpa [translateEquiv,← add_assoc,h₂,zero_add] using h
  simp_rw [ha]
  rw [Finset.sum_comm]
  unfold polynomial harmonicCoeff
  apply Finset.sum_congr rfl
  intro d _
  change (∑ a, (↑(Real.sqrt (p a*p (a+d))) * K a (a+d) : ℂ).re * sign s d) =
    (∑ a, (Real.sqrt (p a*p (a+d)) : ℂ)*K a (a+d)).re * sign s d
  rw [Complex.re_sum, Finset.sum_mul]

theorem polynomial_mean (h₂ : ∀ x : G, x+x=0) (c : G → ℝ) :
    (∑ s : AddChar G ℂ, polynomial univ c s)/(Fintype.card G : ℝ) = c 0 := by
  classical
  unfold polynomial
  rw [Finset.sum_comm]
  have hz (s : AddChar G ℂ) : sign s (0:G) = 1 := by simp [sign]
  have h (x : G) : ∑ s : AddChar G ℂ, sign s x =
      if x=0 then (Fintype.card G : ℝ) else 0 := by
    simpa only [hz,mul_one] using sign_orthog h₂ x 0
  simp_rw [← Finset.mul_sum,h,mul_ite,mul_zero]
  simp

theorem polynomial_variance (h₂ : ∀ x : G, x+x=0) (c : G → ℝ) :
    (∑ s : AddChar G ℂ, (polynomial univ c s-c 0)^2)/(Fintype.card G : ℝ) =
      ∑ d ∈ Finset.univ.erase 0, (c d)^2 := by
  classical
  have he (s : AddChar G ℂ) : polynomial univ c s-c 0 =
      polynomial (Finset.univ.erase 0) c s := by
    unfold polynomial
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset G))
      (fun d => c d * sign s d) (Finset.mem_univ 0)
    have hz : sign s (0:G) = 1 := by simp [sign]
    rw [hz, mul_one] at h
    linarith
  simp_rw [he]
  rw [uniform_parseval h₂]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp [hcard]

/-- Sharp variance after any quotient compression for which p is the
pushed-forward branch distribution and K is its centered effect. -/
theorem one_query_variance_bound (h₂ : ∀ x : G, x+x=0)
    (p : G → ℝ) (K : G → G → ℂ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hsym : ∀ a b, ‖K a b‖ = ‖K b a‖)
    (hrow : ∀ a, (∑ b, ‖K a b‖^2) ≤ 1/4)
    (L : ℝ) (hL : 0 ≤ L) (hmax : ∀ d : G, d ≠ 0 → overlap p translateEquiv d ≤ L) :
    (∑ s : AddChar G ℂ,
      (centeredAcceptance p K s -
        ((∑ s' : AddChar G ℂ, centeredAcceptance p K s')/(Fintype.card G : ℝ)))^2) /
        (Fintype.card G : ℝ) ≤ L/4 := by
  simp_rw [one_query_fourier_expansion h₂]
  rw [polynomial_mean h₂, polynomial_variance h₂]
  calc
    _ ≤ ∑ d ∈ Finset.univ.erase 0, ‖harmonicCoeff p translateEquiv K d‖^2 := by
      apply Finset.sum_le_sum
      intro d _
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
    _ ≤ L/4 := harmonic_selected_energy p translateEquiv K hp hp1 hsym hrow
      (Finset.univ.erase 0) L hL (fun d hd => hmax d (Finset.mem_erase.mp hd).1)

end
end Nightfall.GEv6
