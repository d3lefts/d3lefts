import GEParallelOptimum

namespace Nightfall.GEv6.Mix
open Classical
open Finset Nightfall.GEv6.LocalMove Nightfall.GEv6.ParallelOptimum
noncomputable section

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (p : Word n → ℝ)

/-- The restriction of a translation-invariant law to any coset equals its
mass times the uniform row, including cosets of mass zero. -/
theorem invariant_coset_restriction
    (hi : ∀ x (c : C), p (x + c.val) = p x) (x y : Word n) :
    (if y ∈ cosetSet C x then p y else 0) =
      (∑ z ∈ cosetSet C x, p z) *
      (if y ∈ cosetSet C x then 1 / ((cosetSet C x).card : ℝ) else 0) := by
  classical
  have he (z : Word n) (hz : z ∈ cosetSet C x) : p z = p x := by
    have hd : z - x ∈ C := (mem_filter.mp hz).2
    have h := hi x ⟨z-x,hd⟩
    change p (x + (z-x)) = p x at h
    rwa [show x+(z-x)=z by abel] at h
  have hm : (∑ z ∈ cosetSet C x, p z) = ((cosetSet C x).card : ℝ) * p x := by
    calc
      _ = ∑ _z ∈ cosetSet C x, p x := sum_congr rfl he
      _ = _ := by simp
  by_cases hy : y ∈ cosetSet C x
  · rw [if_pos hy, if_pos hy, he y hy, hm]
    have hc : ((cosetSet C x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (cosetSet_nonempty C x)).ne'
    field_simp
  · simp [hy]

/-- Sampling a representative from p and then an independent uniform
codeword gives the same expectation for every test function. -/
theorem invariant_uniform_code_average
    (hi : ∀ x (c : C), p (x + c.val) = p x) (f : Word n → ℝ) :
    (∑ x, p x * ((∑ c : C, f (x + c.val)) / Fintype.card C)) = ∑ x, p x * f x := by
  classical
  have hshift (c : C) : (∑ x, p x * f (x + c.val)) = ∑ x, p x * f x := by
    calc
      _ = ∑ x, p (x+c.val) * f (x+c.val) := by simp_rw [hi]
      _ = _ := Equiv.sum_comp (Equiv.addRight c.val) (fun x => p x * f x)
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hshift]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul, hc]

end
end Nightfall.GEv6.Mix
