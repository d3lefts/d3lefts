import Nullity

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem pow_den_pos (j : ℕ) (hj : 0 < j) : 0 < (2 : ℝ)^j - 1 := by
  have h : (2 : ℝ)^0 < 2^j := pow_lt_pow_right₀ (by norm_num) hj
  simpa using sub_pos.mpr h

theorem layer_zero_outside (a : I → V) (j : ℕ) (S R : Finset I)
    (h : R ∉ retained a S) : layer a j S R = 0 := by
  have hn : S ≠ R := fun e => h (e ▸ self_retained a S)
  simp [layer, identityKernel, H, h, hn]

theorem layer_diagonal (a : I → V) (j : ℕ) (hj : 0 < j) (S : Finset I) :
    layer a j S S = ((2 : ℝ)^j - (2 : ℝ)^nullity a S) / ((2 : ℝ)^j - 1) := by
  have hd := ne_of_gt (pow_den_pos j hj)
  simp [layer, identityKernel, H, self_retained, multiplicity_pow]
  field_simp
  <;> ring

theorem layer_off_diagonal (a : I → V) (j : ℕ) (S R : Finset I)
    (h : R ∈ retained a S) (hne : R ≠ S) :
    layer a j S R = 1 / ((2 : ℝ)^j - 1) := by
  simp [layer, identityKernel, H, h, Ne.symm hne]

theorem layer_nonneg (a : I → V) (j : ℕ) (hj : 0 < j) (S R : Finset I)
    (hS : nullity a S ≤ j) : 0 ≤ layer a j S R := by
  by_cases h : R ∈ retained a S
  · by_cases hRS : R = S
    · subst R
      rw [layer_diagonal a j hj]
      apply div_nonneg _ (le_of_lt (pow_den_pos j hj))
      exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) hS)
    · rw [layer_off_diagonal a j S R h hRS]
      positivity
  · rw [layer_zero_outside a j S R h]

theorem layer_mass (a : I → V) (j : ℕ) (S : Finset I) :
    (∑ R, layer a j S R) = 1 := by
  classical
  have hret : (∑ R : Finset I, if R ∈ retained a S then (1 : ℝ) else 0) =
      (multiplicity a S : ℝ) := by
    simp [← Finset.sum_filter, multiplicity]
  simp only [layer, Finset.sum_add_distrib, ← Finset.sum_div, H, Finset.sum_sub_distrib]
  rw [hret]
  simp [identityKernel, eq_comm]

theorem layer_descends (a : I → V) (j : ℕ) (hj : 0 < j)
    (S R : Finset I) (hS : nullity a S ≤ j) (h : layer a j S R ≠ 0) :
    R ⊆ S ∧ frequency a R = frequency a S ∧ nullity a R < j := by
  have hr : R ∈ retained a S := by
    by_contra h'
    exact h (layer_zero_outside a j S R h')
  obtain ⟨hs,hf⟩ := (mem_retained a S R).1 hr
  refine ⟨hs,hf,?_⟩
  by_cases he : R = S
  · subst R
    have hn : nullity a S ≠ j := by
      intro he
      apply h
      rw [layer_diagonal a j hj, he, sub_self, zero_div]
    omega
  · exact (nullity_strict a S R hr he).trans_le hS

theorem layer_fixes_primitive (a : I → V) (j : ℕ) (S : Finset I)
    (hS : primitive a S) : layer a j S = identityKernel S := by
  funext R
  have hm : multiplicity a S = 1 := by simp [multiplicity, retained_primitive a S hS]
  by_cases he : S = R
  · subst R; simp [layer, identityKernel, H, retained_primitive a S hS, hm]
  · simp [layer, identityKernel, H, retained_primitive a S hS, he, Ne.symm he]

theorem compose_identity_left (L : Kernel I) (S R : Finset I) :
    compose identityKernel L S R = L S R := by
  classical
  simp [compose, identityKernel]

/-- Actual descending product of the manuscript's layer operators has
nonnegative coefficients, unit mass, and only primitive sub-supports.
The degree hypothesis is replaced by the stronger nullity hypothesis. -/
theorem projection_row (a : I → V) (d : ℕ) (S : Finset I)
    (hS : nullity a S ≤ d) :
    (∀ R, 0 ≤ projectionKernel a d S R) ∧
    (∑ R, projectionKernel a d S R) = 1 ∧
    (∀ R, projectionKernel a d S R ≠ 0 →
      R ⊆ S ∧ primitive a R ∧ frequency a R = frequency a S) := by
  classical
  induction d generalizing S with
  | zero =>
    have hp : primitive a S := by unfold primitive; omega
    refine ⟨?_,?_,?_⟩
    · intro R; simp [projectionKernel, identityKernel]; split <;> norm_num
    · simp [projectionKernel, identityKernel]
    · intro R hR
      have he : S = R := by simpa [projectionKernel, identityKernel] using hR
      subst R
      exact ⟨Subset.rfl,hp,rfl⟩
  | succ d ih =>
    have hd : 0 < d+1 := Nat.succ_pos _
    have hL (U : Finset I) (hU : layer a (d+1) S U ≠ 0) :
        U ⊆ S ∧ frequency a U = frequency a S ∧ nullity a U ≤ d := by
      obtain ⟨hsub,hf,hn⟩ := layer_descends a (d+1) hd S U hS hU
      exact ⟨hsub,hf,Nat.lt_succ_iff.mp hn⟩
    refine ⟨?_,?_,?_⟩
    · intro R
      change 0 ≤ ∑ U, layer a (d+1) S U * projectionKernel a d U R
      apply Finset.sum_nonneg
      intro U _
      by_cases hz : layer a (d+1) S U = 0
      · simp [hz]
      · exact mul_nonneg (layer_nonneg a (d+1) hd S U hS)
          ((ih U (hL U hz).2.2).1 R)
    · simp only [projectionKernel, compose]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      calc
        _ = ∑ U, layer a (d+1) S U := by
          apply Finset.sum_congr rfl
          intro U _
          by_cases hz : layer a (d+1) S U = 0
          · simp [hz]
          · rw [(ih U (hL U hz).2.2).2.1, mul_one]
        _ = 1 := layer_mass a (d+1) S
    · intro R hR
      have hx : ∃ U : Finset I, layer a (d+1) S U ≠ 0 ∧
          projectionKernel a d U R ≠ 0 := by
        by_contra! hn
        apply hR
        change (∑ U, layer a (d+1) S U * projectionKernel a d U R) = 0
        apply Finset.sum_eq_zero
        intro U _
        by_cases hz : layer a (d+1) S U = 0
        · simp [hz]
        · simp [hn U hz]
      obtain ⟨U,hU,hUR⟩ := hx
      obtain ⟨hsub,hf,hn⟩ := hL U hU
      obtain ⟨hrsub,hrprim,hrf⟩ := (ih U hn).2.2 R hUR
      exact ⟨hrsub.trans hsub,hrprim,hrf.trans hf⟩

theorem projection_fixes_primitive (a : I → V) (d : ℕ) (S : Finset I)
    (h : primitive a S) : projectionKernel a d S = identityKernel S := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext R
    change compose (layer a (d+1)) (projectionKernel a d) S R = identityKernel S R
    unfold compose
    rw [layer_fixes_primitive a (d+1) S h]
    simpa [identityKernel] using congrFun ih R

section Vector
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

theorem project_degree (a : I → V) (d : ℕ) (p : Poly I E)
    (hp : Degree d p) : Degree d (project a d p) := by
  intro R hR
  unfold project
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : S.card ≤ d
  · have hh := (projection_row a d S ((nullity_le_card a S).trans hs)).2.2 R
    have hz : projectionKernel a d S R = 0 := by
      by_contra hn
      have hc := Finset.card_le_card (hh hn).1
      omega
    simp [hz]
  · simp [hp S (Nat.lt_of_not_ge hs)]

theorem project_primitive (a : I → V) (d : ℕ) (p : Poly I E)
    (hp : Degree d p) : primitivePolynomial a (project a d p) := by
  intro R hR
  unfold project
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : S.card ≤ d
  · have hh := (projection_row a d S ((nullity_le_card a S).trans hs)).2.2 R
    have hz : projectionKernel a d S R = 0 := by
      by_contra hn; exact hR (hh hn).2.1
    simp [hz]
  · simp [hp S (Nat.lt_of_not_ge hs)]

theorem project_fixed (a : I → V) (d : ℕ) (p : Poly I E)
    (hp : primitivePolynomial a p) : project a d p = p := by
  funext R
  unfold project
  calc
    _ = ∑ S, identityKernel S R • p S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : primitive a S
      · rw [projection_fixes_primitive a d S hs]
      · simp [hp S hs]
    _ = p R := by simp [identityKernel]

theorem project_idempotent (a : I → V) (d : ℕ) (p : Poly I E)
    (hp : Degree d p) : project a d (project a d p) = project a d p :=
  project_fixed a d _ (project_primitive a d p hp)

theorem project_add (a : I → V) (d : ℕ) (p q : Poly I E) :
    project a d (p+q) = project a d p + project a d q := by
  funext R; simp [project, smul_add, Finset.sum_add_distrib]

theorem project_smul (a : I → V) (d : ℕ) (c : ℝ) (p : Poly I E) :
    project a d (c • p) = c • project a d p := by
  funext R
  simp only [project, Pi.smul_apply, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_comm]

theorem character_add (s : V →ₗ[ZMod 2] ZMod 2) (v w : V) :
    character s (v+w) = character s v * character s w := by
  unfold character
  rw [map_add]
  rcases bit_cases (s v) with h | h <;> rcases bit_cases (s w) with k | k <;>
    simp [h,k] <;> norm_num

theorem source_monomial (a : I → V) (s : V →ₗ[ZMod 2] ZMod 2) (S : Finset I) :
    (∏ i ∈ S, source a s i) = character s (frequency a S) := by
  induction S using Finset.induction_on with
  | empty => simp [frequency, character]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, ih]
    simp only [frequency, Finset.sum_insert hi, character_add, source]

theorem project_preserves_source (a : I → V) (d : ℕ) (p : Poly I E)
    (hp : Degree d p) (s : V →ₗ[ZMod 2] ZMod 2) :
    evaluate (project a d p) (source a s) = evaluate p (source a s) := by
  classical
  simp only [evaluate, source_monomial, project, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S.card ≤ d
  · obtain ⟨_,hm,hr⟩ := projection_row a d S ((nullity_le_card a S).trans hs)
    calc
      _ = ∑ R, (character s (frequency a S) * projectionKernel a d S R) • p S := by
        apply Finset.sum_congr rfl
        intro R _
        by_cases hz : projectionKernel a d S R = 0
        · simp [hz]
        · rw [(hr R hz).2.2]
      _ = (∑ R, character s (frequency a S) * projectionKernel a d S R) • p S := by
        rw [Finset.sum_smul]
      _ = character s (frequency a S) • p S := by rw [← Finset.mul_sum, hm, mul_one]
  · simp [hp S (Nat.lt_of_not_ge hs)]
end Vector

end
end Nightfall.BinaryCharacterV1
