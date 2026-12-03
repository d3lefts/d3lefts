import GEFourierDual

/-! Projected-law Shannon robustness: entropy is monotone under finite
restriction, and collision entropy of the restricted binary law is
bounded by its tested Walsh coefficients (§11.2). -/
namespace Nightfall.GEv6
open Finset
open Nightfall.StructuralInformation.T2UniformParseval

section Projection
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

noncomputable def finiteEntropyPush (f : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if f x = y then p x else 0

theorem finite_entropy_push_nonnegative (f : X → Y) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (y : Y) : 0 ≤ finiteEntropyPush f p y := by
  exact Finset.sum_nonneg (fun x _ => by split <;> first | exact hp x | exact le_rfl)

theorem finite_entropy_push_total (f : X → Y) (p : X → ℝ) :
    (∑ y, finiteEntropyPush f p y) = ∑ x, p x := by
  unfold finiteEntropyPush
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    exact if_neg (Ne.symm hy)
  · simp

theorem finite_entropy_push_expectation (f : X → Y) (p : X → ℝ) (φ : Y → ℝ) :
    (∑ y, finiteEntropyPush f p y * φ y) = ∑ x, p x * φ (f x) := by
  unfold finiteEntropyPush
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem finite_entropy_push_le (f : X → Y) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) :
    entropy (finiteEntropyPush f p) ≤ entropy p := by
  classical
  let q := finiteEntropyPush f p
  have hle (x : X) : p x ≤ q (f x) := by
    unfold q finiteEntropyPush
    have hn (y : X) : 0 ≤ (if f y = f x then p y else 0) := by
      split
      · exact hp y
      · exact le_rfl
    have h := Finset.single_le_sum (fun y (_ : y ∈ (Finset.univ : Finset X)) => hn y)
      (Finset.mem_univ x)
    simpa only [if_pos rfl, if_true] using h
  have hh (x : X) : p x * (- Real.log (q (f x))) ≤ Real.negMulLog (p x) := by
    by_cases h0 : p x = 0
    · simp [h0]
    have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h0)
    have hl := Real.log_le_log hpos (hle x)
    have hm := mul_le_mul_of_nonneg_left (neg_le_neg hl) (hp x)
    unfold Real.negMulLog
    nlinarith only [hm]
  calc
    entropy q = ∑ y, q y * (- Real.log (q y)) := by
      unfold entropy
      apply Finset.sum_congr rfl
      intro y _
      unfold Real.negMulLog
      ring
    _ = ∑ x, p x * (- Real.log (q (f x))) := finite_entropy_push_expectation f p _
    _ ≤ entropy p := Finset.sum_le_sum (fun x _ => hh x)
end Projection

section Binary
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem binary_walsh_character_card (h₂ : ∀ x : G, x+x=0) :
    Fintype.card (AddChar G ℂ) = Fintype.card G := by
  have h := sign_orthog h₂ (0 : G) 0
  have hz (s : AddChar G ℂ) : sign s (0 : G) = 1 := by simp [sign]
  have hn : (Fintype.card (AddChar G ℂ) : ℝ) = (Fintype.card G : ℝ) := by
    simpa only [hz, one_mul, if_pos rfl, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] using h
  exact_mod_cast hn

/-- Parseval on the task group gives its robust entropy lower bound, in
nats, from a uniform bound on all nontrivial Walsh moments. -/
theorem robust_walsh_parseval_entropy (h₂ : ∀ x : G, x+x=0)
    (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (z : AddChar G ℂ) (hz : ∀ x, sign z x = 1) (eta : ℝ) (hη : 0 ≤ eta)
    (ht : ∀ s, s ≠ z → |walshReal p s| ≤ eta) :
    Real.log (Fintype.card G : ℝ) -
      Real.log (1 + ((Fintype.card G : ℝ) - 1) * eta^2) ≤ entropy p := by
  classical
  let m : ℝ := Fintype.card G
  let U : Finset (AddChar G ℂ) := Finset.univ.erase z
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hc : (U.card : ℝ) = m - 1 := by
    unfold U m
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
      binary_walsh_character_card h₂, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)] <;> norm_num
  have hterm (s : AddChar G ℂ) (hs : s ∈ U) : (walshReal p s)^2 ≤ eta^2 := by
    have ha := ht s (Finset.mem_erase.mp hs).1
    have hmul := mul_le_mul ha ha (abs_nonneg _) hη
    simpa only [← pow_two, sq_abs] using hmul
  have hsum : (∑ s : AddChar G ℂ, (walshReal p s)^2) ≤ 1 + (m - 1) * eta^2 := by
    have hz' : (walshReal p z)^2 = 1 := by rw [walsh_at_trivial p z hz, h1, one_pow]
    have hn : (∑ s ∈ U, (walshReal p s)^2) ≤ ∑ _s ∈ U, eta^2 :=
      Finset.sum_le_sum hterm
    have hcard : (∑ _s ∈ U, eta^2) = (m-1) * eta^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hc]
    rw [hcard] at hn
    have he := Finset.sum_erase_add Finset.univ (fun s : AddChar G ℂ => (walshReal p s)^2)
      (Finset.mem_univ z)
    change (∑ s ∈ U, (walshReal p s)^2) + (walshReal p z)^2 = _ at he
    rw [hz'] at he
    linarith only [he, hn]
  have hparse := walsh_pairing h₂ p p
  simp only [← pow_two] at hparse
  change (∑ s : AddChar G ℂ, (walshReal p s)^2) = m * ∑ x, (p x)^2 at hparse
  have hcap : (∑ x, (p x)^2) ≤ (1 + (m - 1) * eta^2) / m := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm, ← hparse]
    exact hsum
  have hpos : 0 < ∑ x, (p x)^2 := by
    have ha : ∃ x, 0 < p x := by
      by_contra! h
      have hs := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset G)) => h x)
      rw [h1] at hs
      norm_num at hs
    obtain ⟨a, ha⟩ := ha
    exact (sq_pos_of_pos ha).trans_le
      (Finset.single_le_sum (fun x (_ : x ∈ (univ : Finset G)) => sq_nonneg (p x)) (mem_univ a))
  have hnum : 0 < 1 + (m - 1) * eta^2 := by
    have hn : 0 < (1 + (m - 1) * eta^2) / m := hpos.trans_le hcap
    simpa only [zero_mul] using (lt_div_iff₀ hm).mp hn
  have hl := Real.log_le_log hpos hcap
  rw [Real.log_div hnum.ne' hm.ne'] at hl
  change Real.log m - Real.log (1 + (m-1)*eta^2) ≤ entropy p
  linarith only [hl, entropy_ge_collision p hp h1]

theorem walsh_of_finite_entropy_push {X : Type*} [Fintype X]
    (f : X → G) (p : X → ℝ) (s : AddChar G ℂ) :
    walshReal (finiteEntropyPush f p) s = ∑ x, p x * sign s (f x) :=
  finite_entropy_push_expectation f p (sign s)

/-- In the application G is the dual of the chosen subspace and f
restricts the secret to G. All Fourier hypotheses are on that restriction. -/
theorem robust_projected_walsh_entropy {X : Type*} [Fintype X]
    (h₂ : ∀ x : G, x+x=0) (f : X → G) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (z : AddChar G ℂ) (hz : ∀ x, sign z x = 1) (eta : ℝ) (hη : 0 ≤ eta)
    (ht : ∀ s, s ≠ z → |walshReal (finiteEntropyPush f p) s| ≤ eta) :
    Real.log (Fintype.card G : ℝ) -
      Real.log (1 + ((Fintype.card G : ℝ) - 1) * eta^2) ≤ entropy p :=
  (robust_walsh_parseval_entropy h₂ _ (finite_entropy_push_nonnegative f p hp)
    ((finite_entropy_push_total f p).trans h1) z hz eta hη ht).trans
    (finite_entropy_push_le f p hp)
end Binary
end Nightfall.GEv6
