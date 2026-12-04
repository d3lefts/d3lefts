import ObservationOperational

/-! Finite Shannon entropy primitives for the actual Law representation.
Uncompiled source candidates. No caller-supplied entropy inequalities. -/
namespace Nightfall.ObservationCapacity.Operational

open scoped BigOperators

noncomputable def entropyTerm (x : ℝ) : ℝ := -(x * Real.log x)

theorem entropyTerm_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entropyTerm (x*y) = y * entropyTerm x + x * entropyTerm y := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simp [entropyTerm]
  rcases eq_or_lt_of_le hy with h' | h'
  · subst y
    simp [entropyTerm]
  unfold entropyTerm
  rw [Real.log_mul (ne_of_gt h) (ne_of_gt h')]
  ring

theorem shannon_eq_terms {X : Type*} [Fintype X] (p : Law X) :
    shannon p = (∑ x, entropyTerm (p.mass x)) / Real.log 2 := by
  simp [shannon, entropyTerm, Finset.sum_neg_distrib]

theorem mass_le_one {X : Type*} [Fintype X] (p : Law X) (x : X) :
    p.mass x ≤ 1 := by
  classical
  rw [← p.normalized]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

theorem entropyTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ entropyTerm x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simp [entropyTerm]
  unfold entropyTerm
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hx1))

theorem shannon_nonneg {X : Type*} [Fintype X] (p : Law X) :
    0 ≤ shannon p := by
  rw [shannon_eq_terms]
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => entropyTerm_nonneg (p.nonneg x) (mass_le_one p x)
  · exact le_of_lt (Real.log_pos (by norm_num))

/-- Pointwise tangent inequality for entropy, including the zero atom. -/
theorem entropyTerm_tangent {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) :
    entropyTerm x ≤ x * Real.log n + 1/n - x := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    simp [entropyTerm, le_of_lt hn]
  have hnz : n ≠ 0 := ne_of_gt hn
  have hxz : x ≠ 0 := ne_of_gt h
  have hnx : 0 < n*x := mul_pos hn h
  have harg : 0 < 1/(n*x) := one_div_pos.mpr hnx
  have hlog := Real.log_le_sub_one_of_pos harg
  have he : Real.log (1/(n*x)) = -Real.log n - Real.log x := by
    rw [Real.log_div one_ne_zero (ne_of_gt hnx), Real.log_one,
      Real.log_mul hnz hxz]
    ring
  rw [he] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hx
  have heq : x * (1/(n*x) - 1) = 1/n - x := by
    field_simp
    <;> ring
  rw [heq] at hm
  unfold entropyTerm
  linarith

theorem shannon_le_log_card {X : Type*} [Fintype X] (p : Law X) :
    shannon p ≤ Real.log (Fintype.card X : ℝ) / Real.log 2 := by
  classical
  obtain ⟨x,hx⟩ := exists_positive p
  haveI : Nonempty X := ⟨x⟩
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ x, entropyTerm (p.mass x)) ≤ Real.log n := by
    calc
      _ ≤ ∑ x, (p.mass x * Real.log n + 1/n - p.mass x) :=
        Finset.sum_le_sum fun x _ => entropyTerm_tangent (p.nonneg x) hn
      _ = (∑ x, p.mass x) * Real.log n + n * (1/n) - ∑ x, p.mass x := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rfl
      _ = Real.log n := by
        rw [p.normalized, one_mul]
        have he : n*(1/n)=1 := by field_simp
        rw [he]
        ring
  rw [shannon_eq_terms]
  exact div_le_div_of_nonneg_right hsum (le_of_lt (Real.log_pos (by norm_num)))

noncomputable def uniformLaw (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass := fun _ => 1/(Fintype.card X : ℝ)
  nonneg := fun _ => by positivity
  normalized := by
    have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

theorem shannon_uniform {X : Type*} [Fintype X] [Nonempty X] :
    shannon (uniformLaw X) = Real.log (Fintype.card X : ℝ) / Real.log 2 := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos
  rw [shannon_eq_terms]
  change (∑ x : X, entropyTerm (1/n)) / Real.log 2 = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change n * entropyTerm (1/n) / Real.log 2 = Real.log n / Real.log 2
  congr 1
  unfold entropyTerm
  rw [Real.log_div one_ne_zero (ne_of_gt hn), Real.log_one]
  field_simp
  <;> ring

/-- Joint-law entropy chain rule for an actual finite probability law
factorization. The conditional laws may be arbitrary on zero marginals. -/
theorem shannon_chain {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : X → Law Y) (r : Law (X × Y))
    (hr : ∀ x y, r.mass (x,y) = p.mass x * (q x).mass y) :
    shannon r = shannon p + ∑ x, p.mass x * shannon (q x) := by
  classical
  have hs : (∑ z, entropyTerm (r.mass z)) =
      (∑ x, entropyTerm (p.mass x)) +
        ∑ x, p.mass x * ∑ y, entropyTerm ((q x).mass y) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hr, entropyTerm_mul (p.nonneg _) ((q _).nonneg _),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Law.normalized, one_mul]
  simp only [shannon_eq_terms, hs, add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

#print axioms entropyTerm_mul
#print axioms shannon_nonneg
#print axioms entropyTerm_tangent
#print axioms shannon_le_log_card
#print axioms shannon_uniform
#print axioms shannon_chain

end Nightfall.ObservationCapacity.Operational
