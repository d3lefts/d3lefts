import GSClassicalStatements
import GSDuality

/-! Real sign characters, Fourier coefficients of laws, and the uniform law on a code. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

noncomputable def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem sgn_zero : sgn 0 = 1 := if_pos rfl

theorem sgn_one : sgn 1 = -1 := if_neg z2_one_ne

theorem sgn_ne {a : ZMod 2} (h : a ≠ 0) : sgn a = -1 := if_neg h

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
  · rw [add_zero, sgn_zero, one_mul]
  · rw [zero_add, sgn_zero, one_mul]
  · rw [add_zero, sgn_zero, mul_one]
  · rw [z2_add_self, sgn_zero, sgn_one]
    norm_num

theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases z2_cases a with rfl | rfl
  · rw [sgn_zero, abs_one]
  · rw [sgn_one, abs_neg, abs_one]

theorem sgn_le_one (a : ZMod 2) : sgn a ≤ 1 := (le_abs_self _).trans (abs_sgn a).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real character `x ↦ (-1)^(u·x)`. -/
noncomputable def chr (u x : Word ι) : ℝ := sgn (∑ i, u i * x i)

theorem chr_comm (u x : Word ι) : chr u x = chr x u := by
  unfold chr
  rw [dot_comm]

theorem chr_add (u x y : Word ι) : chr u (x + y) = chr u x * chr u y := by
  unfold chr
  rw [← sgn_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem chr_add_left (u v x : Word ι) : chr (u + v) x = chr u x * chr v x := by
  rw [chr_comm, chr_add, chr_comm x u, chr_comm x v]

theorem chr_mul_self (u x : Word ι) : chr u x * chr u x = 1 := by
  unfold chr
  rw [← sgn_add, z2_add_self, sgn_zero]

theorem abs_chr (u x : Word ι) : |chr u x| = 1 := abs_sgn _

theorem chr_le_one (u x : Word ι) : chr u x ≤ 1 := sgn_le_one _

/-- A sum that changes sign under a translation vanishes. -/
theorem sum_eq_zero_of_flip (f : Word ι → ℝ) (c : Word ι) (h : ∀ x, f (x + c) = -f x) :
    ∑ x, f x = 0 := by
  have h1 : ∑ x, f x = -∑ x, f x := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => h x
  linarith

/-- The Fourier coefficient of a function on words. -/
noncomputable def fourier (p : Word ι → ℝ) (u : Word ι) : ℝ := ∑ x, p x * chr u x

theorem sum_chr {x : Word ι} (hx : x ≠ 0) : ∑ u : Word ι, chr u x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine sum_eq_zero_of_flip _ (unitWord i) fun u => ?_
  have h : chr (unitWord i) x = -1 := by
    unfold chr
    rw [sum_unitWord]
    exact sgn_ne hi
  rw [chr_add_left, h, mul_neg_one]

/-- Fourier inversion. -/
theorem fourier_inv (p : Word ι → ℝ) (y : Word ι) :
    ∑ u : Word ι, fourier p u * chr u y = (Fintype.card (Word ι) : ℝ) * p y := by
  unfold fourier
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single y]
  · have h : ∀ u : Word ι, p y * chr u y * chr u y = p y := by
      intro u
      rw [mul_assoc, chr_mul_self, mul_one]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro x _ hx
    have h : ∀ u : Word ι, p x * chr u x * chr u y = p x * chr u (x + y) := by
      intro u
      rw [mul_assoc, ← chr_add]
    simp only [h]
    rw [← Finset.mul_sum, sum_chr, mul_zero]
    intro h0
    apply hx
    funext i
    exact z2_eq_of_add _ _ (congrFun h0 i)
  · intro h
    exact absurd (Finset.mem_univ y) h

theorem card_word_pos : (0 : ℝ) < Fintype.card (Word ι) := by
  exact_mod_cast Fintype.card_pos (α := Word ι)

theorem fourier_injective {p q : Word ι → ℝ} (h : ∀ u, fourier p u = fourier q u) :
    p = q := by
  funext y
  have h1 := fourier_inv p y
  have h2 := fourier_inv q y
  simp only [h] at h1
  exact mul_left_cancel₀ (card_word_pos (ι := ι)).ne' (h1.symm.trans h2)

theorem parseval (p : Word ι → ℝ) :
    ∑ u : Word ι, fourier p u ^ 2 = (Fintype.card (Word ι) : ℝ) * ∑ y, p y ^ 2 := by
  have h : ∀ u : Word ι, fourier p u ^ 2 = ∑ y, p y * (fourier p u * chr u y) := by
    intro u
    rw [pow_two]
    conv_lhs => rw [show fourier p u * fourier p u = fourier p u * ∑ y, p y * chr u y from rfl]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, fourier_inv]
  ring

/-! ### Marginals -/

theorem sum_lawMarginal (A : Finset ι) (p : Word ι → ℝ) (f : Word A → ℝ) :
    ∑ a, lawMarginal A p a * f a = ∑ x, p x * f (restrictWord A x) := by
  classical
  unfold lawMarginal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (restrictWord A x)]
  · rw [if_pos rfl]
  · intro a _ ha
    rw [if_neg (Ne.symm ha), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A Fourier coefficient is an expectation on any marginal containing its support. -/
theorem fourier_eq_marginal (p : Word ι → ℝ) {u : Word ι} {A : Finset ι}
    (hu : ∀ i, i ∉ A → u i = 0) :
    fourier p u = ∑ a, lawMarginal A p a * sgn (∑ i : A, u i * a i) := by
  rw [sum_lawMarginal A p (fun a => sgn (∑ i : A, u i * a i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold chr
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (fun i _ hi => by rw [hu i hi, zero_mul])]
  exact (Finset.sum_coe_sort A (fun i => u i * x i)).symm

theorem off_supp {u : Word ι} (i : ι) (hi : i ∉ diffSites u 0) : u i = 0 := by
  by_contra h
  exact hi ((mem_supp u i).mpr h)

theorem fourier_eq_of_agree {k : ℕ} {p q : Word ι → ℝ} (h : LawAgreement k p q)
    {u : Word ι} (hu : wt u ≤ k) : fourier p u = fourier q u := by
  rw [fourier_eq_marginal p off_supp, fourier_eq_marginal q off_supp, h _ hu]

theorem fourier_close {k : ℕ} {p q : Word ι → ℝ} {T : ℝ}
    (h : ∀ A : Finset ι, A.card ≤ k → tv (lawMarginal A p) (lawMarginal A q) ≤ T)
    {u : Word ι} (hu : wt u ≤ k) : |fourier p u - fourier q u| ≤ 2 * T := by
  rw [fourier_eq_marginal p off_supp, fourier_eq_marginal q off_supp,
    ← Finset.sum_sub_distrib]
  have h1 := h _ hu
  unfold tv at h1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    (by linarith : ∑ a, |lawMarginal (diffSites u 0) p a - lawMarginal (diffSites u 0) q a|
      ≤ 2 * T)
  rw [← sub_mul, abs_mul, abs_sgn, mul_one]

/-! ### The uniform law -/

theorem uniformLaw_mem {C : Code ι} {x : Word ι} (hx : x ∈ C) :
    uniformLaw C x = ((2 : ℝ) ^ Module.finrank (ZMod 2) C)⁻¹ := by
  simp only [uniformLaw, if_pos hx]

theorem uniformLaw_off {C : Code ι} {x : Word ι} (hx : x ∉ C) : uniformLaw C x = 0 := by
  simp only [uniformLaw, if_neg hx]

theorem uniformLaw_add {C : Code ι} {c : Word ι} (hc : c ∈ C) (x : Word ι) :
    uniformLaw C (x + c) = uniformLaw C x := by
  by_cases hx : x ∈ C
  · rw [uniformLaw_mem hx, uniformLaw_mem (C.add_mem hx hc)]
  · rw [uniformLaw_off hx, uniformLaw_off fun h => hx ((C.add_mem_iff_left hc).mp h)]

theorem isLaw_uniform (C : Code ι) : IsLaw (uniformLaw C) := by
  classical
  constructor
  · intro x
    by_cases hx : x ∈ C
    · rw [uniformLaw_mem hx]
      positivity
    · rw [uniformLaw_off hx]
  · unfold uniformLaw
    rw [← Finset.sum_filter, Finset.sum_const, card_code, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

theorem chr_dual {C : Code ι} {u x : Word ι} (hu : u ∈ dualCode C) (hx : x ∈ C) :
    chr u x = 1 := by
  unfold chr
  rw [hu x hx, sgn_zero]

/-- On a function supported on the code, coefficients depend only on the dual coset. -/
theorem fourier_coset {C : Code ι} {p : Word ι → ℝ} (hp : ∀ x, x ∉ C → p x = 0)
    {v : Word ι} (hv : v ∈ dualCode C) (u : Word ι) : fourier p (u + v) = fourier p u := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ C
  · rw [chr_add_left, chr_dual hv hx, mul_one]
  · rw [hp x hx, zero_mul, zero_mul]

theorem fourier_dual {C : Code ι} {p : Word ι → ℝ} (hp : ∀ x, x ∉ C → p x = 0)
    {v : Word ι} (hv : v ∈ dualCode C) : fourier p v = ∑ x, p x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ C
  · rw [chr_dual hv hx, mul_one]
  · rw [hp x hx, zero_mul]

theorem fourier_uniform_dual {C : Code ι} {v : Word ι} (hv : v ∈ dualCode C) :
    fourier (uniformLaw C) v = 1 := by
  rw [fourier_dual (fun x hx => uniformLaw_off hx) hv, (isLaw_uniform C).2]

theorem fourier_uniform_off {C : Code ι} {u : Word ι} (hu : u ∉ dualCode C) :
    fourier (uniformLaw C) u = 0 := by
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ C, ∑ i, u i * c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu hall
  refine sum_eq_zero_of_flip _ c fun x => ?_
  have h : chr u c = -1 := sgn_ne hne
  rw [uniformLaw_add hc, chr_add, h]
  ring

end Nightfall.GeometryOfStatistics
