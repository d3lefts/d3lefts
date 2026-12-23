import GSConcat
import GSSimplexAux
import GSExactMain

/-! The frozen statements on coset concatenation. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

theorem concatDistance : claimConcatDistance := by
  intro α β _ _ _ _ A R g hg hA
  exact concat_distance hg hA

theorem concatSpan : claimConcatSpan := by
  intro α β _ _ _ _ A R g hg
  exact ⟨concat_span hg, fun h ⟨i⟩ => concat_span_top h i⟩

theorem concatDual : claimConcatDual := by
  intro α β _ _ _ _ A R g g' hg' h1
  exact ⟨concat_dual A hg' h1, coset_dual_min hg' h1, concat_dualOrder hg' h1⟩

/-! ### The simplex block -/

theorem mem_simplex {x : Word (Fin 7)} : x ∈ simplex ↔ x 2 = x 0 + x 1 ∧ x 4 = x 0 + x 3 ∧
    x 5 = x 1 + x 3 ∧ x 6 = x 0 + x 1 + x 3 := Iff.rfl

theorem wt_seven (x : Word (Fin 7)) : wt x = (if x 0 ≠ 0 then 1 else 0) +
    (if x 1 ≠ 0 then 1 else 0) + (if x 2 ≠ 0 then 1 else 0) + (if x 3 ≠ 0 then 1 else 0) +
    (if x 4 ≠ 0 then 1 else 0) + (if x 5 ≠ 0 then 1 else 0) + (if x 6 ≠ 0 then 1 else 0) := by
  rw [wt_eq_sum, Fin.sum_univ_seven]

theorem simplex_wt {x : Word (Fin 7)} (hx : x ∈ simplex) (h0 : x ≠ 0) : wt x = 4 := by
  obtain ⟨h2, h4, h5, h6⟩ := mem_simplex.mp hx
  rw [wt_seven, h2, h4, h5, h6]
  refine simplex_weight (x 0) (x 1) (x 3) ?_
  by_contra hall
  push Not at hall
  obtain ⟨k0, k1, k3⟩ := hall
  apply h0
  funext i
  fin_cases i
  · exact k0
  · exact k1
  · show x 2 = 0
    rw [h2, k0, k1, add_zero]
  · exact k3
  · show x 4 = 0
    rw [h4, k0, k3, add_zero]
  · show x 5 = 0
    rw [h5, k1, k3, add_zero]
  · show x 6 = 0
    rw [h6, k0, k1, k3, add_zero, add_zero]

/-- The simplex word with coordinates `a, b, c` at the sites 0, 1, 3. -/
def simplexWord (a b c : ZMod 2) : Word (Fin 7) :=
  ![a, b, a + b, c, a + c, b + c, a + b + c]

theorem simplexWord_mem (a b c : ZMod 2) : simplexWord a b c ∈ simplex :=
  mem_simplex.mpr ⟨rfl, rfl, rfl, rfl⟩

theorem simplex_ne_bot : simplex ≠ ⊥ := by
  intro h
  have h1 : simplexWord 1 0 0 = 0 :=
    (Submodule.mem_bot (ZMod 2)).mp (h ▸ simplexWord_mem 1 0 0)
  exact z2_one_ne (congrFun h1 0)

theorem simplex_minDist : minDist simplex = 4 := by
  obtain ⟨c, hc, hc0, hw⟩ := exists_minWord simplex_ne_bot
  rw [← hw]
  exact simplex_wt hc hc0

theorem simplex_spanWeight : spanWeight simplex = 4 := by
  refine le_antisymm (spanWeight_le fun x hx => mem_low hx ?_) ?_
  · by_cases h0 : x = 0
    · rw [h0]
      simp [wt, diffSites]
    · exact (simplex_wt hx h0).le
  · rw [← simplex_minDist]
    exact minDist_le_spanWeight simplex_ne_bot

theorem simplex_cosetDist : cosetDist simplex 1 = 3 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨simplexWord 1 0 0, simplexWord_mem 1 0 0, ?_⟩
    rw [wt_seven]
    exact simplex_coset_one
  · obtain ⟨r, hr, h⟩ := cosetDist_spec simplex 1
    obtain ⟨h2, h4, h5, h6⟩ := mem_simplex.mp hr
    rw [← h, wt_seven]
    simp only [Pi.add_apply, Pi.one_apply, h2, h4, h5, h6]
    exact simplex_coset (r 0) (r 1) (r 3)

theorem ones_not_simplex : (1 : Word (Fin 7)) ∉ simplex := by
  intro h
  have h1 : cosetDist simplex 1 ≤ wt (0 : Word (Fin 7)) := cosetDist_le (by rwa [zero_add])
  rw [simplex_cosetDist] at h1
  have h2 : wt (0 : Word (Fin 7)) = 0 := by simp [wt, diffSites]
  omega

theorem ones_dual : (1 : Word (Fin 7)) ∈ dualCode simplex := by
  intro c hc
  obtain ⟨h2, h4, h5, h6⟩ := mem_simplex.mp hc
  rw [Fin.sum_univ_seven]
  simp only [Pi.one_apply, one_mul, h2, h4, h5, h6]
  exact simplex_ones (c 0) (c 1) (c 3)

theorem ones_ones : ∑ j, (1 : Word (Fin 7)) j * (1 : Word (Fin 7)) j = 1 := by
  rw [Fin.sum_univ_seven]
  simp only [Pi.one_apply, one_mul]
  exact seven_ones

theorem simplex_dual : dualCode (simplex ⊔ Submodule.span (ZMod 2) {(1 : Word (Fin 7))}) =
    simplex := by
  ext v
  rw [mem_dual_block]
  constructor
  · rintro ⟨h1, h2⟩
    have k : ∀ a b c : ZMod 2, v 0 * a + v 1 * b + v 2 * (a + b) + v 3 * c + v 4 * (a + c) +
        v 5 * (b + c) + v 6 * (a + b + c) = 0 := by
      intro a b c
      have h := h1 _ (simplexWord_mem a b c)
      rw [Fin.sum_univ_seven] at h
      exact h
    rw [Fin.sum_univ_seven] at h2
    simp only [Pi.one_apply, mul_one] at h2
    have k1 := k 1 0 0
    have k2 := k 0 1 0
    have k3 := k 0 0 1
    simp only [mul_one, mul_zero, add_zero, zero_add] at k1 k2 k3
    exact mem_simplex.mpr (simplex_self (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) k1 k2 k3 h2)
  · intro hv
    obtain ⟨h2, h4, h5, h6⟩ := mem_simplex.mp hv
    constructor
    · intro c hc
      obtain ⟨k2, k4, k5, k6⟩ := mem_simplex.mp hc
      rw [Fin.sum_univ_seven, h2, h4, h5, h6, k2, k4, k5, k6]
      exact simplex_orth (v 0) (v 1) (v 3) (c 0) (c 1) (c 3)
    · rw [dot_comm]
      exact ones_dual v hv

/-! ### Separation -/

section Next
variable {α : Type} [Fintype α] [DecidableEq α] {A : Code α}

theorem next_distance (hA : A ≠ ⊥) (hd : 2 ≤ minDist A) :
    minDist (cosetConcat A simplex 1) = 4 := by
  rw [(concat_distance ones_not_simplex hA).1 simplex_ne_bot, simplex_minDist,
    simplex_cosetDist]
  omega

theorem next_span (hs : 2 ≤ spanWeight A) :
    spanWeight (cosetConcat A simplex 1) = 3 * spanWeight A := by
  have hA : A ≠ ⊤ := by
    rintro rfl
    have h1 : spanWeight (⊤ : Code α) ≤ 1 := by
      refine spanWeight_le ?_
      by_contra hlt
      have hne : low (⊤ : Code α) 1 ≠ ⊤ := fun h => hlt (le_of_eq h.symm)
      obtain ⟨i, hi⟩ := exists_missing hne
      exact hi (mem_low Submodule.mem_top (wt_unit_le i))
    omega
  rw [concat_span ones_not_simplex (Or.inl hA), simplex_spanWeight, simplex_cosetDist]
  omega

theorem next_dual (hA : A ≠ ⊥) (hh : 2 ≤ dualOrder A) :
    dualOrder (cosetConcat A simplex 1) = 3 * dualOrder A := by
  rw [concat_dualOrder ones_dual ones_ones hA, simplex_dual, simplex_spanWeight,
    simplex_cosetDist]
  omega

end Next

theorem ne_bot_of_minDist {α : Type} [Fintype α] [DecidableEq α] {A : Code α}
    (h : 2 ≤ minDist A) : A ≠ ⊥ := by
  rintro rfl
  have h0 : minDist (⊥ : Code α) = 0 := by
    unfold minDist
    convert Nat.sInf_empty
    ext w
    constructor
    · rintro ⟨c, hc, hc0, _⟩
      exact absurd ((Submodule.mem_bot (ZMod 2)).mp hc) hc0
    · intro h
      exact absurd h (Set.notMem_empty w)
  omega

theorem levels {α : Type} [i : Fintype α] [d : DecidableEq α] {A : Code α}
    (hd : 2 ≤ minDist A) (hs : 2 ≤ spanWeight A) (hh : 2 ≤ dualOrder A) (L : ℕ) :
    2 ≤ minDist (Memory.next^[L] ⟨α, i, d, A⟩).code ∧
    (1 ≤ L → minDist (Memory.next^[L] ⟨α, i, d, A⟩).code = 4) ∧
    spanWeight (Memory.next^[L] ⟨α, i, d, A⟩).code = 3 ^ L * spanWeight A ∧
    dualOrder (Memory.next^[L] ⟨α, i, d, A⟩).code = 3 ^ L * dualOrder A := by
  induction L with
  | zero =>
    refine ⟨hd, fun h => absurd h (by norm_num), ?_, ?_⟩
    · rw [pow_zero, one_mul]
      rfl
    · rw [pow_zero, one_mul]
      rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    generalize Memory.next^[L] ⟨α, i, d, A⟩ = B at ih ⊢
    obtain ⟨h1, _, h2, h3⟩ := ih
    have hpos : 1 ≤ 3 ^ L := Nat.one_le_pow _ _ (by norm_num)
    have hs' : 2 ≤ spanWeight B.code := by
      rw [h2]
      nlinarith
    have hh' : 2 ≤ dualOrder B.code := by
      rw [h3]
      nlinarith
    have hB := ne_bot_of_minDist h1
    have e1 : minDist B.next.code = 4 := next_distance hB h1
    have e2 : spanWeight B.next.code = 3 * spanWeight B.code := next_span hs'
    have e3 : dualOrder B.next.code = 3 * dualOrder B.code := next_dual hB hh'
    refine ⟨by rw [e1]; norm_num, fun _ => e1, ?_, ?_⟩
    · rw [e2, h2, pow_succ]
      ring
    · rw [e3, h3, pow_succ]
      ring

theorem separation : claimSeparation := by
  intro α i d A hd hs hh L hL
  obtain ⟨h1, h2, h3, h4⟩ := levels hd hs hh L
  refine ⟨h2 hL, fun r b => ?_, h3, h4, fun ζ hζ => ?_⟩
  · rw [← h2 hL]
    exact certThreshold (ne_bot_of_minDist h1) b
  · rw [← h3]
    exact span_le_detOrder _ ζ hζ

end Nightfall.GeometryOfStatistics
