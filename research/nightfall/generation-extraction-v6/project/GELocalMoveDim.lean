import GELocalMoveCosets

/-! Generation and Extraction v6, Section 8: cardinality-to-dimension conversion.

A binary subspace `D ≤ F₂ⁿ` has `2^{dim D}` elements.  Consequently, for a uniform
codeword of a linear code `C` of dimension `r` and `A_k = dim V_k`, the local-move
component label has entropy exactly `(r - A_k) log 2` nats, i.e. `r - A_k` bits, and
there are exactly `2^{r - A_k}` components. -/

namespace Nightfall.GEv6.LocalMove

open Finset Real

variable {n : ℕ}

open Classical in
/-- A binary subspace has `2^{dim}` elements. -/
theorem card_filter_mem_eq_pow (D : Submodule (ZMod 2) (Word n)) :
    (univ.filter (fun v : Word n => v ∈ D)).card = 2 ^ Module.finrank (ZMod 2) D := by
  have h1 : Fintype.card D = (univ.filter (fun v : Word n => v ∈ D)).card :=
    Fintype.card_of_subtype _ (fun x => by simp)
  rw [← h1]
  first
    | rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card]
    | rw [card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card]

/-- `A_k ≤ r`. -/
theorem finrank_lowSpan_le (C : Submodule (ZMod 2) (Word n)) (k : ℕ) :
    Module.finrank (ZMod 2) (lowSpan C k) ≤ Module.finrank (ZMod 2) C :=
  Submodule.finrank_mono (lowSpan_le C k)

theorem card_codeSet_eq_pow (C : Submodule (ZMod 2) (Word n)) :
    (codeSet C).card = 2 ^ Module.finrank (ZMod 2) C := by
  unfold codeSet
  exact card_filter_mem_eq_pow C

open Classical in
/-- **Component-label entropy in dimension form.** For a uniform codeword of `C`,
`H(K) = (r - A_k) · log 2` nats with `r = dim C` and `A_k = dim V_k`. -/
theorem component_label_entropy_finrank (C : Submodule (ZMod 2) (Word n)) (k : ℕ) :
    ∑ c ∈ (codeSet C).image (label C k),
        negMulLog ((((codeSet C).filter (fun y => label C k y = c)).card : ℝ) /
          (codeSet C).card) =
      ((Module.finrank (ZMod 2) C : ℝ) - Module.finrank (ZMod 2) (lowSpan C k)) * log 2 := by
  rw [component_label_entropy, card_codeSet_eq_pow, card_filter_mem_eq_pow]
  push_cast
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [Real.log_div (pow_ne_zero _ h2) (pow_ne_zero _ h2), Real.log_pow, Real.log_pow]
  ring

open Classical in
/-- **Number of components.** There are exactly `2^{r - A_k}` local-move components:
`|C| = (#components) · |V_k|`. -/
theorem component_count (C : Submodule (ZMod 2) (Word n)) (k : ℕ) :
    ((codeSet C).image (label C k)).card * 2 ^ Module.finrank (ZMod 2) (lowSpan C k) =
      2 ^ Module.finrank (ZMod 2) C := by
  have hfib : ∀ c ∈ (codeSet C).image (label C k),
      ((codeSet C).filter (fun y => label C k y = c)).card =
        2 ^ Module.finrank (ZMod 2) (lowSpan C k) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxC : x ∈ C := (Finset.mem_filter.mp hx).2
    have hset : (codeSet C).filter (fun y => label C k y = label C k x) =
        univ.filter (fun y => y - x ∈ lowSpan C k) := by
      ext y
      simp only [codeSet, label, Finset.mem_filter, Finset.mem_univ, true_and,
        Submodule.Quotient.eq]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        have e : y = (y - x) + x := by abel
        rw [e]
        exact C.add_mem (lowSpan_le C k h) hxC
    rw [hset, component_card x, card_filter_mem_eq_pow]
  have hsum := Finset.card_eq_sum_card_image (label C k) (codeSet C)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, card_codeSet_eq_pow] at hsum
  exact hsum.symm

open Classical in
/-- Equivalently `#components = 2^{r - A_k}`. -/
theorem component_count_eq_pow_sub (C : Submodule (ZMod 2) (Word n)) (k : ℕ) :
    ((codeSet C).image (label C k)).card =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) (lowSpan C k)) := by
  have h := component_count C k
  have hle := finrank_lowSpan_le C k
  rw [← Nat.sub_add_cancel hle, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0 : ℕ) < 2) _) h

end Nightfall.GEv6.LocalMove
