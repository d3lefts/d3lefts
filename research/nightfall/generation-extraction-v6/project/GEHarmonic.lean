import GECommon

/-! Section 4.1: harmonic overlap for actual finite complex coefficients.
The permutation parameter is the bijection d ↦ a+d in the binary label
space. Row-energy and Hermitian symmetry are explicit operator hypotheses;
the quantum effect/compression bridge is a separate theorem. -/
namespace Nightfall.GEv6
open Finset Real

noncomputable def harmonic (p q : ℝ) : ℝ := 2*p*q/(p+q)
noncomputable def average (p q : ℝ) : ℝ := (p+q)/2

theorem harmonic_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ harmonic p q := by
  unfold harmonic
  positivity

theorem average_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ average p q := by unfold average; positivity

theorem harmonic_mul_average (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    harmonic p q * average p q = p*q := by
  by_cases hz : p+q = 0
  · have hpz : p = 0 := by linarith
    subst p
    simp [harmonic, average]
  · unfold harmonic average
    field_simp [hz] <;> ring

theorem harmonic_weighted_cs {A : Type*} [Fintype A]
    (p q z : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    (∑ a, Real.sqrt (p a*q a)*z a)^2 ≤
      (∑ a, harmonic (p a) (q a)) *
        (∑ a, average (p a) (q a)*z a^2) := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A)
    (fun a => Real.sqrt (harmonic (p a) (q a)))
    (fun a => Real.sqrt (average (p a) (q a))*z a)
  have hprod (a : A) :
      Real.sqrt (harmonic (p a) (q a)) *
        (Real.sqrt (average (p a) (q a))*z a) =
      Real.sqrt (p a*q a)*z a := by
    rw [← mul_assoc, ← Real.sqrt_mul (harmonic_nonneg _ _ (hp a) (hq a)),
      harmonic_mul_average _ _ (hp a) (hq a)]
  have hs₁ (a : A) : Real.sqrt (harmonic (p a) (q a))^2 =
      harmonic (p a) (q a) := Real.sq_sqrt (harmonic_nonneg _ _ (hp a) (hq a))
  have hs₂ (a : A) : (Real.sqrt (average (p a) (q a))*z a)^2 =
      average (p a) (q a)*z a^2 := by
    rw [mul_pow, Real.sq_sqrt (average_nonneg _ _ (hp a) (hq a))]
  simpa only [hprod, hs₁, hs₂] using h

theorem harmonic_complex_cs {A : Type*} [Fintype A]
    (p q : A → ℝ) (z : A → ℂ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    ‖∑ a, (Real.sqrt (p a*q a) : ℂ)*z a‖^2 ≤
      (∑ a, harmonic (p a) (q a)) *
        (∑ a, average (p a) (q a)*‖z a‖^2) := by
  classical
  have htri : ‖∑ a, (Real.sqrt (p a*q a) : ℂ)*z a‖ ≤
      ∑ a, Real.sqrt (p a*q a)*‖z a‖ := by
    calc
      _ ≤ ∑ a, ‖(Real.sqrt (p a*q a) : ℂ)*z a‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : 0 ≤ ∑ a, Real.sqrt (p a*q a)*‖z a‖ :=
    Finset.sum_nonneg fun a _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) hpos).mpr htri).trans
    (harmonic_weighted_cs p q (fun a => ‖z a‖) hp hq)

section Fourier
variable {A : Type*} [Fintype A]
noncomputable def overlap (p : A → ℝ) (E : A → A ≃ A) (d : A) : ℝ :=
  ∑ a, harmonic (p a) (p (E a d))
noncomputable def harmonicCoeff (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (d : A) : ℂ :=
  ∑ a, (Real.sqrt (p a*p (E a d)) : ℂ)*K a (E a d)
noncomputable def frequencyEnergy (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (d : A) : ℝ :=
  ∑ a, average (p a) (p (E a d))*‖K a (E a d)‖^2
noncomputable def frequencyRatio (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (d : A) : ℝ :=
  ‖harmonicCoeff p E K d‖^2 / overlap p E d

theorem overlap_nonneg (p : A → ℝ) (E : A → A ≃ A) (hp : ∀ a, 0 ≤ p a)
    (d : A) : 0 ≤ overlap p E d :=
  Finset.sum_nonneg fun a _ => harmonic_nonneg _ _ (hp a) (hp (E a d))

theorem harmonic_frequency (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (hp : ∀ a, 0 ≤ p a) (d : A) :
    ‖harmonicCoeff p E K d‖^2 ≤ overlap p E d * frequencyEnergy p E K d :=
  harmonic_complex_cs p (fun a => p (E a d)) (fun a => K a (E a d))
    hp (fun a => hp (E a d))

theorem frequency_ratio_bound (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (hp : ∀ a, 0 ≤ p a) (d : A) :
    frequencyRatio p E K d ≤ frequencyEnergy p E K d := by
  unfold frequencyRatio
  by_cases hz : overlap p E d = 0
  · rw [hz, div_zero]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (average_nonneg _ _ (hp a) (hp (E a d))) (sq_nonneg _)
  · have hpos : 0 < overlap p E d :=
      lt_of_le_of_ne (overlap_nonneg p E hp d) (Ne.symm hz)
    apply (div_le_iff₀ hpos).2
    simpa only [mul_comm] using harmonic_frequency p E K hp d

/-- All frequencies' weighted energy is bounded by the actual row-energy
budget, using the bijections and Hermitian entry-norm symmetry. -/
theorem harmonic_ratio_total (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hsym : ∀ a b, ‖K a b‖ = ‖K b a‖)
    (hrow : ∀ a, (∑ b, ‖K a b‖^2) ≤ 1/4) :
    (∑ d, frequencyRatio p E K d) ≤ 1/4 := by
  classical
  have hperm : (∑ d, frequencyEnergy p E K d) =
      ∑ a, ∑ b, average (p a) (p b)*‖K a b‖^2 := by
    unfold frequencyEnergy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Equiv.sum_comp (E a) (fun b => average (p a) (p b)*‖K a b‖^2)
  have hrowSum : (∑ a, ∑ b, p a*‖K a b‖^2) ≤ 1/4 := by
    calc
      _ = ∑ a, p a*(∑ b, ‖K a b‖^2) := by simp only [Finset.mul_sum]
      _ ≤ ∑ a, p a*(1/4) := Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (hrow a) (hp a))
      _ = 1/4 := by rw [← Finset.sum_mul, hp1, one_mul]
  have hcol : (∑ a, ∑ b, p b*‖K a b‖^2) =
      ∑ a, ∑ b, p a*‖K a b‖^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hsym b a]
  have hsplit : (∑ a, ∑ b, average (p a) (p b)*‖K a b‖^2) =
      ((∑ a, ∑ b, p a*‖K a b‖^2) +
        (∑ a, ∑ b, p b*‖K a b‖^2))/2 := by
    have hterm (a b : A) : average (p a) (p b)*‖K a b‖^2 =
        (p a*‖K a b‖^2 + p b*‖K a b‖^2)/2 := by
      unfold average
      ring
    simp only [hterm, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  calc
    (∑ d, frequencyRatio p E K d) ≤ ∑ d, frequencyEnergy p E K d :=
      Finset.sum_le_sum (fun d _ => frequency_ratio_bound p E K hp d)
    _ = _ := hperm
    _ = _ := hsplit
    _ ≤ 1/4 := by rw [hcol]; linarith

theorem harmonic_ratio_identity (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (hp : ∀ a, 0 ≤ p a) (d : A) :
    ‖harmonicCoeff p E K d‖^2 =
      overlap p E d * frequencyRatio p E K d := by
  unfold frequencyRatio
  by_cases hz : overlap p E d = 0
  · have h := harmonic_frequency p E K hp d
    rw [hz, zero_mul] at h
    have hzero := le_antisymm h (sq_nonneg ‖harmonicCoeff p E K d‖)
    simp [hz, hzero]
  · field_simp [hz]

/-- Taking D to be the nonzero frequency set gives the Parseval variance
bound once the Fourier representation has been established. -/
theorem harmonic_selected_energy (p : A → ℝ) (E : A → A ≃ A)
    (K : A → A → ℂ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hsym : ∀ a b, ‖K a b‖ = ‖K b a‖)
    (hrow : ∀ a, (∑ b, ‖K a b‖^2) ≤ 1/4)
    (D : Finset A) (L : ℝ) (hL : 0 ≤ L)
    (hmax : ∀ d ∈ D, overlap p E d ≤ L) :
    (∑ d ∈ D, ‖harmonicCoeff p E K d‖^2) ≤ L/4 := by
  classical
  have hr (d : A) : 0 ≤ frequencyRatio p E K d :=
    div_nonneg (sq_nonneg _) (overlap_nonneg p E hp d)
  have hsub : (∑ d ∈ D, frequencyRatio p E K d) ≤
      ∑ d, frequencyRatio p E K d :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun d _ _ => hr d)
  calc
    _ = ∑ d ∈ D, overlap p E d * frequencyRatio p E K d :=
      Finset.sum_congr rfl (fun d _ => harmonic_ratio_identity p E K hp d)
    _ ≤ ∑ d ∈ D, L * frequencyRatio p E K d :=
      Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (hmax d hd) (hr d))
    _ = L * (∑ d ∈ D, frequencyRatio p E K d) := by rw [Finset.mul_sum]
    _ ≤ L*(1/4) := mul_le_mul_of_nonneg_left
      (hsub.trans (harmonic_ratio_total p E K hp hp1 hsym hrow)) hL
    _ = L/4 := by ring
end Fourier

/-- Entropy accounting for a sequence of quotient merges. Each positive
round pays four eta and costs at most two original reads. -/
theorem entropy_round_budget (H : ℕ → ℝ) (n reads : ℕ) (eta : ℝ)
    (he : 0 < eta) (hfinal : 0 ≤ H n)
    (hstep : ∀ i < n, 4*eta ≤ H i-H (i+1))
    (hreads : reads ≤ 2*n) :
    (reads : ℝ) ≤ H 0/(2*eta) := by
  have hsum := Finset.sum_le_sum
    (s := Finset.range n) (f := fun _ => 4*eta) (g := fun i => H i-H (i+1))
    (fun i hi => hstep i (Finset.mem_range.mp hi))
  rw [finite_ledger] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hreadR : (reads : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast hreads
  have hm := mul_le_mul_of_nonneg_right hreadR (by positivity : 0 ≤ 2*eta)
  apply (le_div_iff₀ (by positivity : 0 < 2*eta)).2
  nlinarith
end Nightfall.GEv6
