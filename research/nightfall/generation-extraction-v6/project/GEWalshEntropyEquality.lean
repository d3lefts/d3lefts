import GEWalshCollision

/-! Both equality constraints for the locality-three lower endpoint. -/
namespace Nightfall.GEv6
open Finset

section EntropyEquality
variable {X : Type*} [Fintype X]

theorem collision_entropy_positive_atoms (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (c : ℝ) (hc : 0 < c)
    (hcol : (∑ x, (p x)^2) = c) (hent : entropy p = -Real.log c) :
    ∀ x, p x ≠ 0 → p x = c := by
  classical
  let gap (x : X) : ℝ := p x * Real.log c + (p x)^2/c-p x-p x*Real.log (p x)
  have hgap (x : X) : 0 ≤ gap x := by
    by_cases hz : p x = 0
    · simp [gap,hz]
    · have hx := lt_of_le_of_ne (hp x) (Ne.symm hz)
      have hh := Real.log_le_sub_one_of_pos (div_pos hx hc)
      rw [Real.log_div hz hc.ne'] at hh
      have hm := mul_le_mul_of_nonneg_left hh (hp x)
      dsimp [gap]
      have he : p x*(p x/c-1) = (p x)^2/c-p x := by ring
      rw [he,mul_sub] at hm
      linarith
  have hent' : (∑ x, p x * Real.log (p x)) = Real.log c := by
    unfold entropy Real.negMulLog at hent
    simp_rw [neg_mul] at hent
    rw [Finset.sum_neg_distrib] at hent
    linarith
  have hsum : (∑ x, gap x) = 0 := by
    unfold gap
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,← Finset.sum_div,hp1,hcol,one_mul,div_self hc.ne',hent']
    ring
  intro x hz
  by_contra hne
  have hx := lt_of_le_of_ne (hp x) (Ne.symm hz)
  have hd : p x/c ≠ 1 := by
    intro he
    exact hne (by simpa using (div_eq_iff hc.ne').mp he)
  have hh := Real.log_lt_sub_one_of_pos (div_pos hx hc) hd
  rw [Real.log_div hz hc.ne'] at hh
  have hm := mul_lt_mul_of_pos_left hh hx
  have he : p x*(p x/c-1) = (p x)^2/c-p x := by ring
  rw [he,mul_sub] at hm
  have hpos : 0 < gap x := by dsimp [gap]; linarith
  have hle := Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset X)) => hgap y) (mem_univ x)
  rw [hsum] at hle
  exact (not_lt_of_ge hle) hpos

theorem nine_bit_collision_uniform_support {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hcol : (∑ x, (p x)^2) ≤ 1/512)
    (hent : entropy p = -Real.log (1/512)) :
    (∑ x, (p x)^2) = 1/512 ∧
      ∃ S : Finset X, S.card = 512 ∧ ∀ x, p x = if x ∈ S then 1/512 else 0 := by
  classical
  let c : ℝ := ∑ x, (p x)^2
  have hc : 0 < c := by
    have hn : ∃ x, 0 < p x := by
      by_contra! h
      have hs := Finset.sum_nonpos (fun x (_ : x ∈ (univ : Finset X)) => h x)
      rw [hp1] at hs
      norm_num at hs
    obtain ⟨x,hx⟩ := hn
    exact (sq_pos_of_pos hx).trans_le
      (Finset.single_le_sum (fun y (_ : y ∈ (univ : Finset X)) => sq_nonneg (p y)) (mem_univ x))
  have hce : c = 1/512 := by
    apply le_antisymm hcol
    by_contra! h
    have hlt := Real.log_lt_log hc h
    have he := entropy_ge_collision p hp hp1
    change -Real.log c ≤ entropy p at he
    rw [hent] at he
    linarith
  have ha := collision_entropy_positive_atoms p hp hp1 (1/512) (by norm_num) hce hent
  let S : Finset X := univ.filter (fun x => p x ≠ 0)
  have hf (x : X) : p x = if x ∈ S then 1/512 else 0 := by
    by_cases hx : p x = 0 <;> simp [S,hx,ha]
  have ht : (S.card : ℝ) * (1/512) = 1 := by
    have hs := hp1
    simp_rw [hf] at hs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
    have hfilter : (univ : Finset X).filter (fun a => a ∈ S) = S := by
      ext a
      simp
    rw [hfilter] at hs
    exact hs
  exact ⟨hce, S, by exact_mod_cast (show (S.card : ℝ) = 512 by linarith), hf⟩
end EntropyEquality
end Nightfall.GEv6
