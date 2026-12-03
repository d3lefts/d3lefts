import Mathlib

/-! Weighted sign Gram estimates for the exact and robust shadow
entropy bounds. The row-sum constant retains the diagonal correction. -/
namespace Nightfall.GEv6
open Finset

theorem robust_sign_gram_atom {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (c : I → X → ℝ) (hc : ∀ i x, |c i x| = 1)
    (eta : ℝ) (hη : 0 ≤ eta)
    (hmom : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      |∑ x, p x * (c i x * c j x)| ≤ eta) (a : X) :
    p a ≤ (1 + ((S.card : ℝ) - 1) * eta) / (S.card : ℝ) := by
  classical
  let m : ℝ := S.card
  have hm : 0 < m := by
    change (0 : ℝ) < (S.card : ℝ)
    exact_mod_cast (Finset.card_pos.mpr hS : 0 < S.card)
  have hc2 (i : I) (x : X) : c i x * c i x = 1 := by
    have h := sq_abs (c i x)
    rw [hc i x] at h
    nlinarith only [h]
  let z (i j : I) : ℝ := ∑ x, p x * ((c i a * c j a) * (c i x * c j x))
  have hdiag (i : I) : z i i = 1 := by
    unfold z
    simp only [hc2, one_mul, mul_one, h1]
  have hoff (i j : I) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : z i j ≤ eta := by
    have hz : z i j = (c i a * c j a) * ∑ x, p x * (c i x * c j x) := by
      unfold z
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    calc
      z i j ≤ |z i j| := le_abs_self _
      _ = |∑ x, p x * (c i x * c j x)| := by simp only [hz, abs_mul, hc, one_mul]
      _ ≤ eta := hmom i hi j hj hij
  have hrow (i : I) (hi : i ∈ S) : (∑ j ∈ S, z i j) ≤ 1 + (m - 1) * eta := by
    have hcard : ((S.erase i).card : ℝ) = m - 1 := by
      dsimp [m]
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Nat.succ_le_of_lt (Finset.card_pos.mpr hS))]
      norm_num
    have hlt : (∑ j ∈ S.erase i, z i j) ≤ ∑ _j ∈ S.erase i, eta := by
      apply Finset.sum_le_sum
      intro j hj
      have hh := Finset.mem_erase.mp hj
      exact hoff i j hi hh.2 (Ne.symm hh.1)
    calc
      _ = (∑ j ∈ S.erase i, z i j) + 1 := by
        rw [← hdiag i, Finset.sum_erase_add _ _ hi]
      _ ≤ (∑ _j ∈ S.erase i, eta) + 1 := by simpa only [add_comm 1] using add_le_add_right hlt (1 : ℝ)
      _ = _ := by simp [hcard, add_comm]
  let f (x : X) : ℝ := ∑ i ∈ S, c i a * c i x
  have hfa : f a = m := by simp [f, m, hc2]
  have hex : (∑ x, p x * (f x)^2) = ∑ i ∈ S, ∑ j ∈ S, z i j := by
    calc
      _ = ∑ x, ∑ i ∈ S, ∑ j ∈ S,
            p x * ((c i a * c j a) * (c i x * c j x)) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [f, pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm] <;> rfl
  have hlo : p a * m^2 ≤ ∑ x, p x * (f x)^2 := by
    rw [← hfa]
    exact Finset.single_le_sum (fun x _ => mul_nonneg (hp x) (sq_nonneg _)) (Finset.mem_univ a)
  have hup : (∑ x, p x * (f x)^2) ≤ m * (1 + (m - 1) * eta) := by
    rw [hex]
    calc
      _ ≤ ∑ _i ∈ S, (1 + (m - 1) * eta) := Finset.sum_le_sum hrow
      _ = _ := by simp [m] <;> ring
  change p a ≤ (1 + (m - 1) * eta) / m
  apply (le_div_iff₀ hm).mpr
  by_contra! hn
  have hbad := mul_lt_mul_of_pos_right hn hm
  nlinarith only [hlo.trans hup, hbad]

/-- The exact case recovers the reciprocal clique-size atom bound. -/
theorem orthogonal_sign_gram_atom {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (c : I → X → ℝ) (hc : ∀ i x, |c i x| = 1)
    (hmom : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∑ x, p x * (c i x * c j x) = 0)
    (a : X) : p a ≤ 1 / (S.card : ℝ) := by
  simpa using robust_sign_gram_atom S hS p hp h1 c hc 0 le_rfl
    (fun i hi j hj hij => by simp [hmom i hi j hj hij]) a

theorem shannon_lower_of_uniform_atom_bound {X : Type*} [Fintype X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (b : ℝ) (hb : 0 < b) (hmax : ∀ x, p x ≤ b) :
    -Real.log b ≤ ∑ x, Real.negMulLog (p x) := by
  have hterm (x : X) : p x * (-Real.log b) ≤ Real.negMulLog (p x) := by
    by_cases h : p x = 0
    · simp [h]
    have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm h)
    have hl := Real.log_le_log hpos (hmax x)
    have hs := mul_le_mul_of_nonneg_left (neg_le_neg hl) (hp x)
    unfold Real.negMulLog
    nlinarith only [hs]
  calc
    _ = ∑ x, p x * (-Real.log b) := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun x _ => hterm x)

theorem robust_sign_gram_entropy {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (c : I → X → ℝ) (hc : ∀ i x, |c i x| = 1)
    (eta : ℝ) (hη : 0 ≤ eta)
    (hmom : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      |∑ x, p x * (c i x * c j x)| ≤ eta) :
    Real.log (S.card : ℝ) - Real.log (1 + ((S.card : ℝ) - 1) * eta) ≤
      ∑ x, Real.negMulLog (p x) := by
  have hm : (1 : ℝ) ≤ S.card := by
    exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr hS) : 1 ≤ S.card)
  have hm' : (0 : ℝ) < S.card := lt_of_lt_of_le zero_lt_one hm
  have ha : 0 < 1 + ((S.card : ℝ) - 1) * eta :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hm) hη)
  have h := shannon_lower_of_uniform_atom_bound p hp h1 _
    (div_pos ha hm') (robust_sign_gram_atom S hS p hp h1 c hc eta hη hmom)
  rw [Real.log_div ha.ne' hm'.ne', neg_sub] at h
  exact h

end Nightfall.GEv6
