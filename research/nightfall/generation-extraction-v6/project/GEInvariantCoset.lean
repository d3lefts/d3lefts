import GEParallelOptimum

namespace Nightfall.GEv6.Mix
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

end
end Nightfall.GEv6.Mix
