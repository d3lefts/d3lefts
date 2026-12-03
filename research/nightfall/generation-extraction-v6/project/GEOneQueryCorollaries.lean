import GEOneQueryConditional

/-! Section 4.2 (`thm:onequery`), remaining clauses: the Bayes estimate `T` (posterior mean
given the reads) has `E(g - T)² ≤ η` over a uniform secret; Chebyshev with `η = ε²δ`; and
`H₂(π) ≤ log₂(|R| + 1)` when `π` is supported on `R ∪ {0}`. -/

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.GEv6 Nightfall.StructuralInformation.T2UniformParseval

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

attribute [local instance] quotFintype

open Classical

/-! ### Reindexing the posterior -/

theorem qchar_mul_self (L : Submodule (ZMod 2) V) (t : AddChar (V ⧸ L) ℂ) (c : V ⧸ L) :
    t c * t c = 1 := by
  rw [← AddChar.map_add_eq_mul, binary_add_self_zero, AddChar.map_zero_eq_one]

/-- Pointwise product of characters of `V ⧸ L`. -/
noncomputable def mulQ (L : Submodule (ZMod 2) V) (t t' : AddChar (V ⧸ L) ℂ) :
    AddChar (V ⧸ L) ℂ where
  toFun c := t c * t' c
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro c d
    simp only [AddChar.map_add_eq_mul]
    ring

theorem post_post (L : Submodule (ZMod 2) V) (s0 : AddChar V ℂ) (t t' : AddChar (V ⧸ L) ℂ) :
    post L (post L s0 t) t' = post L s0 (mulQ L t t') := by
  ext x
  rw [post_apply, post_apply, post_apply]
  show s0 x * t (Submodule.Quotient.mk x) * t' (Submodule.Quotient.mk x) =
    s0 x * (t (Submodule.Quotient.mk x) * t' (Submodule.Quotient.mk x))
  ring

theorem mulQ_invol (L : Submodule (ZMod 2) V) (t : AddChar (V ⧸ L) ℂ) :
    Function.Involutive (mulQ L t) := by
  intro t'
  ext c
  show t c * (t c * t' c) = t' c
  rw [← mul_assoc, qchar_mul_self, one_mul]

theorem post_invol (L : Submodule (ZMod 2) V) (t : AddChar (V ⧸ L) ℂ) :
    Function.Involutive (fun s : AddChar V ℂ => post L s t) := by
  intro s
  ext x
  show s x * t (Submodule.Quotient.mk x) * t (Submodule.Quotient.mk x) = s x
  rw [mul_assoc, qchar_mul_self, mul_one]

/-- The Bayes estimate depends only on the transcript. -/
theorem postMean_post (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ) (s0 : AddChar V ℂ)
    (t : AddChar (V ⧸ L) ℂ) : postMean L f (post L s0 t) = postMean L f s0 := by
  unfold postMean
  congr 1
  simp only [post_post]
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (mulQ_invol L t))
    (fun t' => f (post L s0 t'))

/-- Total squared error of the Bayes estimate is the sum of posterior variances. -/
theorem mse_eq_sum_postVar (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ) :
    ∑ s, (f s - postMean L f s) ^ 2 = ∑ s0, postVar L f s0 := by
  have hN : (Fintype.card (V ⧸ L) : ℝ) ≠ 0 := by positivity
  have hshift : ∀ t : AddChar (V ⧸ L) ℂ, ∑ s, (f s - postMean L f s) ^ 2 =
      ∑ s0, (f (post L s0 t) - postMean L f s0) ^ 2 := by
    intro t
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (post_invol L t))]
    apply Finset.sum_congr rfl
    intro s0 _
    simp only [Function.Involutive.coe_toPerm, postMean_post]
  have hR : ∑ t : AddChar (V ⧸ L) ℂ, ∑ s0, (f (post L s0 t) - postMean L f s0) ^ 2 =
      (Fintype.card (V ⧸ L) : ℝ) * ∑ s0, postVar L f s0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s0 _
    unfold postVar
    field_simp
  have hL : ∑ _t : AddChar (V ⧸ L) ℂ, ∑ s, (f s - postMean L f s) ^ 2 =
      (Fintype.card (V ⧸ L) : ℝ) * ∑ s, (f s - postMean L f s) ^ 2 := by
    rw [← card_addChar_quot L, Finset.sum_mul]
    simp only [one_mul]
  have hsum : ∑ _t : AddChar (V ⧸ L) ℂ, ∑ s, (f s - postMean L f s) ^ 2 =
      ∑ t : AddChar (V ⧸ L) ℂ, ∑ s0, (f (post L s0 t) - postMean L f s0) ^ 2 :=
    Finset.sum_congr rfl (fun t _ => hshift t)
  rw [hL, hR] at hsum
  exact mul_left_cancel₀ hN hsum

theorem card_addChar_pos : 0 < (Fintype.card (AddChar V ℂ) : ℝ) := by
  have : 0 < Fintype.card (AddChar V ℂ) := Fintype.card_pos_iff.mpr ⟨1⟩
  exact_mod_cast this

/-- **Mean-square error of the Bayes estimate.** If every posterior variance is at most
`η`, then `E_s (g(s) - T(s))² ≤ η` for a uniform secret `s`. -/
theorem bayes_mse_le (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ) (η : ℝ)
    (h : ∀ s0, postVar L f s0 ≤ η) :
    (∑ s, (f s - postMean L f s) ^ 2) / (Fintype.card (AddChar V ℂ) : ℝ) ≤ η := by
  rw [mse_eq_sum_postVar, div_le_iff₀ card_addChar_pos]
  calc ∑ s0, postVar L f s0 ≤ ∑ _s0 : AddChar V ℂ, η := Finset.sum_le_sum (fun s0 _ => h s0)
    _ = η * (Fintype.card (AddChar V ℂ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Chebyshev.** With `η = ε²δ`, the fraction of secrets with `|g - T| > ε` is `≤ δ`. -/
theorem bayes_tail_le (L : Submodule (ZMod 2) V) (f : AddChar V ℂ → ℝ) (ε δ : ℝ)
    (hε : 0 < ε) (h : ∀ s0, postVar L f s0 ≤ ε ^ 2 * δ) :
    ((Finset.univ.filter (fun s => ε < |f s - postMean L f s|)).card : ℝ) ≤
      δ * (Fintype.card (AddChar V ℂ) : ℝ) := by
  have hmse := bayes_mse_le L f (ε ^ 2 * δ) h
  rw [div_le_iff₀ card_addChar_pos] at hmse
  set A := Finset.univ.filter (fun s : AddChar V ℂ => ε < |f s - postMean L f s|)
  have hA : (A.card : ℝ) * ε ^ 2 ≤ ∑ s, (f s - postMean L f s) ^ 2 := by
    calc (A.card : ℝ) * ε ^ 2 = ∑ _s ∈ A, ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ A, (f s - postMean L f s) ^ 2 := by
          apply Finset.sum_le_sum
          intro s hs
          have h1 : ε < |f s - postMean L f s| := (Finset.mem_filter.mp hs).2
          have h2 : ε ^ 2 < |f s - postMean L f s| ^ 2 := by
            exact pow_lt_pow_left₀ h1 hε.le (by norm_num)
          rw [sq_abs] at h2
          exact h2.le
      _ ≤ ∑ s, (f s - postMean L f s) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun s _ _ => sq_nonneg _)
  have hε2 : 0 < ε ^ 2 := by positivity
  nlinarith

/-! ### `H(π) ≤ log(|R| + 1)` -/

theorem negMulLog_le_aux (n x : ℝ) (hn : 0 < n) (hx : 0 ≤ x) :
    Real.negMulLog x ≤ (if 0 < x then 1 / n else 0) - x + x * Real.log n := by
  rcases hx.lt_or_eq with hx0 | hx0
  · rw [if_pos hx0]
    have hy := Real.log_le_sub_one_of_pos (show 0 < 1 / (n * x) by positivity)
    have hlog : Real.log (1 / (n * x)) = -(Real.log n + Real.log x) := by
      rw [one_div, Real.log_inv, Real.log_mul hn.ne' hx0.ne']
    rw [hlog] at hy
    have hm := mul_le_mul_of_nonneg_left hy hx0.le
    have key : x * (-(Real.log n + Real.log x)) = -x * Real.log x - x * Real.log n := by ring
    have e : x * (1 / (n * x) - 1) = 1 / n - x := by
      field_simp
    rw [key, e] at hm
    unfold Real.negMulLog
    linarith
  · subst hx0
    simp

/-- Entropy of a probability vector with at most `n` positive atoms is `≤ log n`. -/
theorem entropy_le_log_card (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (n : ℕ) (hn : 0 < n) (hsupp : (Finset.univ.filter (fun a => 0 < w a)).card ≤ n) :
    entropy w ≤ Real.log n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold entropy
  calc ∑ a, Real.negMulLog (w a) ≤
        ∑ a, ((if 0 < w a then 1 / (n : ℝ) else 0) - w a + w a * Real.log n) :=
        Finset.sum_le_sum (fun a _ => negMulLog_le_aux n (w a) hnR (hw a))
    _ = ((Finset.univ.filter (fun a => 0 < w a)).card : ℝ) / n - 1 + Real.log n := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.log n := by
        have hc : ((Finset.univ.filter (fun a => 0 < w a)).card : ℝ) ≤ n := by
          exact_mod_cast hsupp
        have : ((Finset.univ.filter (fun a => 0 < w a)).card : ℝ) / n ≤ 1 :=
          (div_le_one hnR).mpr hc
        linarith

/-- **The label-count cap.** If `π` is supported on `R ∪ {0}` then
`H₂(π)/(2η) ≤ log₂(|R| + 1)/(2η)`, so the read rule uses at most that many reads. -/
theorem read_cap_label_count (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (R : Finset V) (hR : ∀ a, 0 < w a → a ∈ insert (0 : V) R) (η : ℝ) (hη : 0 < η) :
    entropy w / (2 * η * Real.log 2) ≤ Real.log (R.card + 1) / (2 * η * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : Finset.univ.filter (fun a => 0 < w a) ⊆ insert (0 : V) R := by
    intro a ha
    exact hR a (Finset.mem_filter.mp ha).2
  have hcard : (Finset.univ.filter (fun a => 0 < w a)).card ≤ R.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h := entropy_le_log_card w hw hw1 (R.card + 1) (Nat.succ_pos _) hcard
  push_cast at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- **Theorem 4.2, all clauses.** One deterministic, nonadaptive read set `S` depending
only on `π`; `|S| ≤ rank(supp π)`, `|S| ≤ H₂(π)/(2η) ≤ log₂(|R|+1)/(2η)`; for every effect
and every transcript `Var(g | reads) ≤ η`; hence the Bayes estimate `T` has
`E(g - T)² ≤ η`. -/
theorem one_query_simulation_full (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (R : Finset V) (hR : ∀ a, 0 < w a → a ∈ insert (0 : V) R) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset V, (∀ a ∈ S, 0 < w a) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (R : Set V)) ∧
      (S.card : ℝ) ≤ entropy w / (2 * η * Real.log 2) ∧
      entropy w / (2 * η * Real.log 2) ≤ Real.log (R.card + 1) / (2 * η * Real.log 2) ∧
      ∀ K : V → V → ℂ, IsEffect K →
        (∀ s0 : AddChar V ℂ,
          postVar (Submodule.span (ZMod 2) (S : Set V)) (acceptance w K) s0 ≤ η) ∧
        (∑ s, (acceptance w K s -
            postMean (Submodule.span (ZMod 2) (S : Set V)) (acceptance w K) s) ^ 2) /
          (Fintype.card (AddChar V ℂ) : ℝ) ≤ η := by
  obtain ⟨S, h1, h2, h3, h4⟩ := one_query_simulation w hw hw1 η hη
  refine ⟨S, h1, h2.trans (rank_cap_labels w (R : Set V) (fun a ha => by
      have := hR a ha
      simpa using this)), h3, read_cap_label_count w hw hw1 R hR η hη, ?_⟩
  intro K hK
  exact ⟨h4 K hK, bayes_mse_le _ _ η (h4 K hK)⟩

end Nightfall.GEv6.OneQuery
