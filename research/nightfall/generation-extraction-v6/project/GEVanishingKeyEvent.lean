import Mathlib

/-! Finite key-law ingredients of the vanishing-error obstruction in §6.3.
No maximal-correlation tensorization is assumed by these elementary lemmas. -/
namespace Nightfall.GEv6.FullRank
open Finset
noncomputable section

theorem balanced_key_event {K : Type*} [Fintype K] [DecidableEq K]
    (p : K → ℝ) (ht : ∑ k, p k = 1) (γ : ℝ) (hγ : 0 < γ)
    (hγ3 : γ ≤ 1/3) (hmax : ∀ k, p k ≤ 1 - γ) :
    ∃ S : Finset K, γ ≤ ∑ k ∈ S, p k ∧ (∑ k ∈ S, p k) ≤ 1 - γ := by
  by_cases hbig : ∃ k, γ ≤ p k
  · obtain ⟨k,hk⟩ := hbig
    exact ⟨{k}, by simpa using hk, by simpa using hmax k⟩
  · push_neg at hbig
    have hex (S : Finset K) (hS : γ ≤ ∑ k ∈ S, p k) :
        ∃ T : Finset K, γ ≤ ∑ k ∈ T, p k ∧ (∑ k ∈ T, p k) < 2*γ := by
      induction S using Finset.induction_on with
      | empty => simp at hS; linarith
      | @insert a S ha ih =>
        by_cases hsmall : γ ≤ ∑ k ∈ S, p k
        · exact ih hsmall
        · refine ⟨insert a S,hS,?_⟩
          rw [Finset.sum_insert ha]
          linarith [hbig a]
    obtain ⟨S,hS,hs'⟩ := hex univ (by rw [ht]; linarith)
    exact ⟨S,hS,by linarith⟩

theorem bernoulli_event_variance_floor (p γ : ℝ)
    (hg : 0 ≤ γ) (h₁ : γ ≤ p) (h₂ : p ≤ 1-γ) :
    γ*(1-γ) ≤ p*(1-p) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- The manuscript event argument, in finite form. The centered covariance
is written in terms of a pair's marginal probabilities and mismatch. -/
theorem balanced_event_forces_error (p q δ γ r : ℝ) (hγ : 0 < γ) (hγ3 : γ ≤ 1/3)
    (hp : γ ≤ p) (hp' : p ≤ 1-γ) (hδ : 0 ≤ δ)
    (hq : |q-p| ≤ δ) (hr : r < 1)
    (hc : (p*(1-p) + q*(1-q) - (δ - (p-q)^2)) / 2 ≤
      r * Real.sqrt (p*(1-p) * (q*(1-q)))) :
    min (γ/2) ((1-r)*γ*(1-γ)) ≤ δ := by
  by_contra! hsmall
  have hδγ : δ < γ/2 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδr : δ < (1-r)*γ*(1-γ) := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hqL : γ-δ ≤ q := by linarith [(abs_le.mp hq).1]
  have hqR : q ≤ 1-(γ-δ) := by linarith [(abs_le.mp hq).2]
  have hvp := bernoulli_event_variance_floor p γ hγ.le hp hp'
  have hvq := bernoulli_event_variance_floor q (γ-δ) (by linarith) hqL hqR
  let A := p*(1-p)
  let B := q*(1-q)
  let t := Real.sqrt (A*B)
  have hγcomp : 0 < 1-γ := by linarith
  have hA : 0 ≤ A := le_trans (mul_nonneg hγ.le hγcomp.le) hvp
  have hB : 0 ≤ B := by
    apply le_trans (mul_nonneg _ _) hvq <;> linarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = A*B := Real.sq_sqrt (mul_nonneg hA hB)
  have hhalf : γ*(1-γ)/2 ≤ B := by
    apply le_trans _ hvq
    nlinarith [mul_nonneg (show 0 ≤ γ/2-δ by linarith) hγcomp.le,
      mul_nonneg (show 0 ≤ γ-δ by linarith) hδ]
  have hsum : 2*t ≤ A+B := by
    have hab : 0 ≤ A+B := add_nonneg hA hB
    by_contra! h
    nlinarith [sq_nonneg (A-B),
      mul_pos (show 0 < 2*t-(A+B) by linarith)
        (show 0 < 2*t+(A+B) by linarith)]
  have hlow : γ*(1-γ) ≤ 2*t := by
    have hpositive : 0 < γ*(1-γ) := mul_pos hγ hγcomp
    have hAB := mul_le_mul hvp hhalf (by positivity : 0 ≤ γ*(1-γ)/2) hA
    by_contra! h
    nlinarith [mul_pos (show 0 < γ*(1-γ)-2*t by linarith)
      (show 0 < γ*(1-γ)+2*t by linarith)]
  change (A + B - (δ-(p-q)^2))/2 ≤ r*t at hc
  have hcharge : (1-r)*(γ*(1-γ)) ≤ (1-r)*(2*t) :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  nlinarith [sq_nonneg (p-q)]

end
end Nightfall.GEv6.FullRank
