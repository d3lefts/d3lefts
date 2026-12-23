import GSExactStatements
import GSAux
import OrderMain

/-! Remark 7.8: the constant phase, for every code. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of a shift is read off any marginal that contains its support. -/
theorem shiftTrace_marginal (A : Finset ι) (g : Word ι) (hg : ∀ i, i ∉ A → g i = 0)
    (M : Op ι) :
    ∑ p : Word A, marginal A M p (p + restrictWord A g) = ∑ x : Word ι, M x (x + g) := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single (x + g)]
  · rw [Finset.sum_eq_single (restrictWord A x)]
    · refine if_pos ⟨rfl, rfl, fun i hi => ?_⟩
      rw [Pi.add_apply, hg i hi, add_zero]
    · intro p _ hp
      exact if_neg fun h => hp h.1.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun p _ => if_neg fun h => hy ?_
    obtain ⟨h1, h2, h3⟩ := h
    funext i
    by_cases hi : i ∈ A
    · have e1 : x i = p ⟨i, hi⟩ := congrFun h1 ⟨i, hi⟩
      have e2 : y i = p ⟨i, hi⟩ + g i := congrFun h2 ⟨i, hi⟩
      rw [e2, ← e1, Pi.add_apply]
    · rw [Pi.add_apply, hg i hi, add_zero]
      exact (h3 i hi).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem constAmplitude_shift {C : Code ι} {g : Word ι} (hg : g ∈ C) (x : Word ι) :
    phaseAmplitude C (fun _ => 1) (x + g) = phaseAmplitude C (fun _ => 1) x := by
  have h : x + g ∈ C ↔ x ∈ C := C.add_mem_iff_left hg
  by_cases hx : x ∈ C
  · simp only [phaseAmplitude, if_pos hx, if_pos (h.mpr hx)]
  · simp only [phaseAmplitude, if_neg hx, if_neg (fun h' => hx (h.mp h'))]

/-- A state with shift expectation one is invariant under the shift. -/
theorem shift_invariant {N : Op ι} (hN : density N) {g : Word ι}
    (h : ∑ x : Word ι, N x (x + g) = 1) (z x : Word ι) : N z x = N z (x + g) := by
  let v : Word ι → Word ι → ℂ := fun x => basisVec x + (-1 : ℂ) • basisVec (x + g)
  have hform : ∀ x, form N (v x) (v x) =
      N x x - N x (x + g) - star (N x (x + g)) + N (x + g) (x + g) := by
    intro x
    simp only [v, form_add_left, form_add_right, form_smul_left, form_smul_right,
      form_basis_basis, star_neg, star_one]
    rw [hN.1.1 (x + g) x]
    ring
  have hsum : ∑ x : Word ι, form N (v x) (v x) = 0 := by
    simp only [hform, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← star_sum, h, hN.2, star_one]
    have h2 : ∑ x : Word ι, N (x + g) (x + g) = 1 := by
      rw [← hN.2]
      exact Equiv.sum_comp (Equiv.addRight g) (fun x => N x x)
    rw [h2]
    ring
  have hre : ∑ x : Word ι, (form N (v x) (v x)).re = 0 := by
    rw [← Complex.re_sum, hsum, Complex.zero_re]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => (hN.1.2 (v x) : 0 ≤ (form N (v x) (v x)).re))).mp hre x (Finset.mem_univ x)
  have hk := psd_kernel hN.1 (v x) hz z
  simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (N z _), ← Finset.mul_sum, sum_mul_basis] at hk
  linear_combination hk

theorem uda_constant (C : Code ι) :
    UDA (max (dualOrder C) (spanWeight C)) (phaseMemory C (fun _ => 1)) := by
  classical
  have hu : ∀ c ∈ C, ‖(fun _ => 1 : Word ι → ℂ) c‖ = 1 := fun _ _ => norm_one
  have hρ := density_phaseMemory C (fun _ => 1) hu
  refine ⟨hρ, fun N hN hag => ?_⟩
  have hNs := competitor_supported C (phaseMemory_supported C _) hN.1 (le_max_left _ _) hag
  have hstep : ∀ g ∈ C, wt g ≤ spanWeight C → ∀ z x, N z x = N z (x + g) := by
    intro g hg hw
    refine shift_invariant hN ?_
    have hoff : ∀ i, i ∉ diffSites g 0 → g i = 0 := by
      intro i hi
      by_contra h
      exact hi ((mem_supp g i).mpr h)
    have hA := hag (diffSites g 0) (hw.trans (le_max_right _ _))
    rw [← shiftTrace_marginal (diffSites g 0) g hoff N, ← hA,
      shiftTrace_marginal (diffSites g 0) g hoff]
    refine Eq.trans ?_ hρ.2
    refine Finset.sum_congr rfl fun x _ => ?_
    show phaseAmplitude C (fun _ => 1) x * star (phaseAmplitude C (fun _ => 1) (x + g)) = _
    rw [constAmplitude_shift hg]
    rfl
  have hall : ∀ h ∈ low C (spanWeight C), ∀ z x, N z x = N z (x + h) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem g hg => exact hstep g hg.1 hg.2
    | zero =>
      intro z x
      rw [add_zero]
    | add h₁ h₂ _ _ ih₁ ih₂ =>
      intro z x
      rw [ih₁ z x, ih₂ z (x + h₁), add_assoc]
    | smul t h₁ _ ih =>
      intro z x
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero]
      · rw [zmod2_eq_one t ht, one_smul]
        exact ih z x
  rw [low_spanWeight] at hall
  have hflat : ∀ x ∈ C, ∀ y ∈ C, N x y = N 0 0 := by
    intro x hx y hy
    have e1 := hall y hy x 0
    have e2 := hall x hx 0 0
    rw [zero_add] at e1 e2
    rw [← e1, hN.1.1 x 0, ← e2, ← hN.1.1 0 0]
  have hflatρ : ∀ x ∈ C, ∀ y ∈ C, phaseMemory C (fun _ => 1) x y =
      phaseMemory C (fun _ => 1) 0 0 := by
    intro x hx y hy
    show phaseAmplitude C (fun _ => 1) x * star (phaseAmplitude C (fun _ => 1) y) =
      phaseAmplitude C (fun _ => 1) 0 * star (phaseAmplitude C (fun _ => 1) 0)
    have e1 := constAmplitude_shift hx 0
    have e2 := constAmplitude_shift hy 0
    rw [zero_add] at e1 e2
    rw [e1, e2]
  have htr : ∀ M : Op ι, codeSupported (C : Set (Word ι)) M →
      (∀ x ∈ C, ∀ y ∈ C, M x y = M 0 0) → (∑ x : Word ι, M x x) = 1 →
      M 0 0 * ∑ x : Word ι, (if x ∈ C then 1 else 0 : ℂ) = 1 := by
    intro M hM hf ht
    refine Eq.trans ?_ ht
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [if_pos hx, mul_one, hf x hx x hx]
    · rw [if_neg hx, mul_zero, hM x x (Or.inl hx)]
  have t1 := htr N hNs hflat hN.2
  have t2 := htr _ (phaseMemory_supported C _) hflatρ hρ.2
  have h00 : N 0 0 = phaseMemory C (fun _ => 1) 0 0 := by
    linear_combination (phaseMemory C (fun _ => 1) 0 0) * t1 - (N 0 0) * t2
  ext x y
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · rw [hflat x hx y hy, hflatρ x hx y hy, h00]
    · rw [hNs x y (Or.inr hy), phaseMemory_supported C _ x y (Or.inr hy)]
  · rw [hNs x y (Or.inl hx), phaseMemory_supported C _ x y (Or.inl hx)]

theorem constant_order (C : Code ι) :
    detOrder (phaseMemory C (fun _ => 1)) = max (dualOrder C) (spanWeight C) := by
  have hu : ∀ c ∈ C, ‖(fun _ => 1 : Word ι → ℂ) c‖ = 1 := fun _ _ => norm_one
  refine le_antisymm (Nat.sInf_le (uda_constant C)) (max_le ?_ (span_le_detOrder C _ hu))
  by_contra h
  exact not_uda_below_dualOrder C (not_le.mp h) (detOrder_spec C _ hu)

end Nightfall.GeometryOfStatistics
