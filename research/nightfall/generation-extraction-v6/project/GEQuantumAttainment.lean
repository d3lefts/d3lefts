import GEQuantumRecovery

/-! Attainment on a nonempty frequency slice, via the actual normalized
Fourier amplitudes. The padded word realization is inherited from
GEQuantumRecovery; no assertion of circuit synthesis is made here. -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval
section
variable {W : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]

noncomputable def fourierOutcome (c : W → ℂ) (y : AddChar W ℂ) : ℂ :=
  (∑ w, (sign y w : ℂ) * c w) / (Real.sqrt (Fintype.card W : ℝ) : ℂ)

noncomputable def sliceState (S : Finset W) (y : AddChar W ℂ) (w : W) : ℂ :=
  if w ∈ S then (sign y w : ℂ) / (Real.sqrt (S.card : ℝ) : ℂ) else 0

theorem normalized_fourier_measurement (h₂ : ∀ w : W, w+w=0) (c : W → ℂ) :
    (∑ y : AddChar W ℂ, ‖fourierOutcome c y‖^2) = ∑ w, ‖c w‖^2 := by
  have hN : 0 < (Fintype.card W : ℝ) := by positivity
  have hs : (Real.sqrt (Fintype.card W : ℝ))^2 = (Fintype.card W : ℝ) :=
    Real.sq_sqrt hN.le
  unfold fourierOutcome
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, hs]
  rw [← Finset.sum_div]
  have h := vector_parseval h₂ c
  simp only [smul_eq_mul] at h
  rw [h]
  field_simp [hN.ne']

theorem slice_state_normalized (h₂ : ∀ w : W, w+w=0) (S : Finset W)
    (hS : S.Nonempty) (y : AddChar W ℂ) :
    (∑ w, ‖sliceState S y w‖^2) = 1 := by
  classical
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have ht (w : W) : ‖sliceState S y w‖^2 =
      if w ∈ S then 1/(S.card : ℝ) else 0 := by
    by_cases hw : w ∈ S
    · simp only [sliceState,if_pos hw,norm_div,Complex.norm_real,Real.norm_eq_abs,
        sign_abs_eq_one h₂,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,
        Real.sq_sqrt hpos.le]
    · simp [sliceState,hw]
  simp_rw [ht]
  rw [← Finset.sum_filter]
  simp [hpos.ne']

theorem slice_fourier_correct_amplitude (h₂ : ∀ w : W, w+w=0)
    (S : Finset W) (y : AddChar W ℂ) :
    fourierOutcome (sliceState S y) y =
      (S.card : ℂ)/((Real.sqrt (S.card : ℝ) : ℂ)*
        (Real.sqrt (Fintype.card W : ℝ) : ℂ)) := by
  classical
  have ht (w : W) : (sign y w : ℂ)*sliceState S y w =
      if w ∈ S then 1/(Real.sqrt (S.card : ℝ) : ℂ) else 0 := by
    by_cases hw : w ∈ S
    · rw [sliceState,if_pos hw,if_pos hw,← mul_div_assoc]
      have h : (sign y w : ℂ)*(sign y w : ℂ) = 1 := by
        exact_mod_cast (show sign y w * sign y w = 1 by
          rw [← pow_two,sign_sq_eq_one h₂])
      rw [h]
    · simp [sliceState,hw]
  unfold fourierOutcome
  simp_rw [ht]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_univ_mem,Finset.sum_const,nsmul_eq_mul]
  ring

theorem slice_fourier_correct_probability (h₂ : ∀ w : W, w+w=0)
    (S : Finset W) (hS : S.Nonempty) (y : AddChar W ℂ) :
    ‖fourierOutcome (sliceState S y) y‖^2 =
      (S.card : ℝ)/(Fintype.card W : ℝ) := by
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hn : 0 < (Fintype.card W : ℝ) := by positivity
  rw [slice_fourier_correct_amplitude h₂]
  simp only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,mul_pow,Real.sq_sqrt hm.le,
    Real.sq_sqrt hn.le]
  field_simp [hm.ne',hn.ne']
  <;> ring

/-- The constructed state is normalized and its complete Fourier
measurement attains the slice/cardinality ratio for every hidden task. -/
theorem quantum_slice_attainment (h₂ : ∀ w : W, w+w=0)
    (S : Finset W) (hS : S.Nonempty) (y : AddChar W ℂ) :
    (∑ w, ‖sliceState S y w‖^2) = 1 ∧
    (∑ z : AddChar W ℂ, ‖fourierOutcome (sliceState S y) z‖^2) = 1 ∧
    ‖fourierOutcome (sliceState S y) y‖^2 =
      (S.card : ℝ)/(Fintype.card W : ℝ) := by
  have h := slice_state_normalized h₂ S hS y
  exact ⟨h,(normalized_fourier_measurement h₂ _).trans h,
    slice_fourier_correct_probability h₂ S hS y⟩
end
end Nightfall.GEv6
