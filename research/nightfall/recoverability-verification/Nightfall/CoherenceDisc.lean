import Nightfall.TraceDual
import Mathlib.Tactic

open scoped BigOperators
namespace Nightfall.Recoverability

/-- The labelled off-diagonal marginal blocks, with possibly different
    retained index sets padded into a common index type. -/
def coherenceRecord {S R : Type*}
    (M : S → Matrix R R ℂ) (z : ℂ) : S → Matrix R R ℂ :=
  fun s => z • M s

theorem coherenceRecord_injective_of_visible {S R : Type*}
    (M : S → Matrix R R ℂ) (s : S) (i j : R) (h : M s i j ≠ 0) :
    Function.Injective (coherenceRecord M) := by
  intro z w hzw
  have hentry := congrFun (congrFun (congrFun hzw s) i) j
  change z * M s i j = w * M s i j at hentry
  exact mul_right_cancel₀ h hentry

theorem coherenceRecord_constant_of_invisible {S R : Type*}
    (M : S → Matrix R R ℂ) (h : ∀ s, M s = 0) (z w : ℂ) :
    coherenceRecord M z = coherenceRecord M w := by
  funext s
  simp [coherenceRecord,h s]

/-- Exact disc-or-point statement within the already established logical
    coherence disc. Positivity and reduction of arbitrary compatible
    density matrices to this parametrization are separate obligations. -/
theorem coherenceDisc_fiber {S R : Type*}
    (M : S → Matrix R R ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((∃ s i j, M s i j ≠ 0) →
      {w : ℂ | ‖w‖ ≤ 1 ∧ coherenceRecord M w = coherenceRecord M z} = {z}) ∧
    ((∀ s i j, M s i j = 0) →
      {w : ℂ | ‖w‖ ≤ 1 ∧ coherenceRecord M w = coherenceRecord M z} =
        {w : ℂ | ‖w‖ ≤ 1}) := by
  classical
  constructor
  · intro h
    obtain ⟨s,i,j,hn⟩ := h
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    constructor
    · intro hw
      exact coherenceRecord_injective_of_visible M s i j hn hw.2
    · rintro rfl
      exact ⟨hz,rfl⟩
  · intro h
    have hzM (s : S) : M s = 0 := by
      ext i j
      exact h s i j
    ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨And.left,fun hw => ⟨hw,coherenceRecord_constant_of_invisible M hzM w z⟩⟩

/-- Unit Gram rows with real inner product one coincide. This is the
    equality case used to propagate coherence along recovered edges. -/
theorem unit_gram_rows_equal {E : Type*} [Fintype E] (a b : E → ℂ)
    (ha : ∑ e, Complex.normSq (a e) = 1)
    (hb : ∑ e, Complex.normSq (b e) = 1)
    (hab : ∑ e, (a e * star (b e)).re = 1) :
    a = b := by
  classical
  have hterm (e : E) :
      Complex.normSq (a e - b e) =
        Complex.normSq (a e) + Complex.normSq (b e) -
          2 * (a e * star (b e)).re := by
    simp [Complex.normSq_apply, Complex.mul_re]
    ring
  have hzero : ∑ e, Complex.normSq (a e - b e) = 0 := by
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,ha,hb,hab]
    norm_num
  funext e
  have he := (Finset.single_le_sum
    (fun x (_ : x ∈ Finset.univ) => Complex.normSq_nonneg (a x - b x))
    (Finset.mem_univ e)).trans_eq hzero
  have he' : Complex.normSq (a e - b e) = 0 :=
    le_antisymm he (Complex.normSq_nonneg _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp he')

/-- A recovered normalized Gram edge identifies its two row vectors;
    the equality propagates along any finite recovered-edge path. -/
theorem gram_rows_along_path {X E : Type*} [Fintype E]
    (row : X → E → ℂ) (edge : X → X → Prop)
    (hn : ∀ x, ∑ e, Complex.normSq (row x e) = 1)
    (he : ∀ x y, edge x y →
      ∑ e, (row x e * star (row y e)).re = 1)
    {x y : X} (h : Relation.ReflTransGen edge x y) : row x = row y := by
  induction h with
  | refl => rfl
  | tail h h' ih =>
    exact ih.trans (unit_gram_rows_equal _ _ (hn _) (hn _) (he _ _ h'))

/-- If the recovered edges connect each label half, every Gram row is
    equal to the representative row of that half. -/
theorem gram_rows_two_halves {X E : Type*} [Fintype E]
    (row : X → E → ℂ) (edge : X → X → Prop) (label : X → Bool)
    (hn : ∀ x, ∑ e, Complex.normSq (row x e) = 1)
    (he : ∀ x y, edge x y →
      ∑ e, (row x e * star (row y e)).re = 1)
    (repr : Bool → X)
    (hc : ∀ x, Relation.ReflTransGen edge (repr (label x)) x) :
    ∃ v : Bool → E → ℂ,
      (∀ b, ∑ e, Complex.normSq (v b e) = 1) ∧
      (∀ x, row x = v (label x)) := by
  exact ⟨fun b => row (repr b),fun b => hn _,fun x => (gram_rows_along_path row edge hn he (hc x)).symm⟩

/-- An inner product of two unit Gram rows lies in the closed unit disc.
    A direct positivity proof avoids any choice of Hilbert-space basis. -/
theorem unit_gram_inner_le {E : Type*} [Fintype E] (a b : E → ℂ)
    (ha : ∑ e, Complex.normSq (a e) = 1)
    (hb : ∑ e, Complex.normSq (b e) = 1) :
    ‖∑ e, a e * star (b e)‖ ≤ 1 := by
  classical
  let c := ∑ e, a e * star (b e)
  let w := fun e => c * b e
  have hterm (e : E) :
      Complex.normSq (a e - w e) =
        Complex.normSq (a e) + Complex.normSq c * Complex.normSq (b e) -
          2 * (star c * (a e * star (b e))).re := by
    change Complex.normSq (a e - c * b e) = _
    simp [Complex.normSq_apply, Complex.mul_re,Complex.mul_im]
    ring
  have hcross : (∑ e, (star c * (a e * star (b e))).re) = Complex.normSq c := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    change (star c * c).re = _
    rw [show star c * c = (Complex.normSq c : ℂ) from Complex.normSq_eq_conj_mul_self.symm]
    simp
  have hnon : 0 ≤ ∑ e, Complex.normSq (a e - w e) :=
    Finset.sum_nonneg (fun e _ => Complex.normSq_nonneg _)
  simp_rw [hterm] at hnon
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum,ha,hb,hcross] at hnon
  have hsq : Complex.normSq c ≤ 1 := by linarith
  rw [Complex.normSq_eq_norm_sq] at hsq
  change ‖c‖ ≤ 1
  nlinarith [norm_nonneg c]

/-- Every point in the coherence disc is the inner product of two
    unit rows of a two-dimensional Gram representation. -/
theorem unit_gram_disc_realization (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ a b : Fin 2 → ℂ,
      (∑ e, Complex.normSq (a e)) = 1 ∧
      (∑ e, Complex.normSq (b e)) = 1 ∧
      (∑ e, a e * star (b e)) = z := by
  let a : Fin 2 → ℂ := fun e => if e = 0 then 1 else 0
  let b : Fin 2 → ℂ := fun e => if e = 0 then star z else
    (Real.sqrt (1 - Complex.normSq z) : ℂ)
  have hnon : 0 ≤ 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  refine ⟨a,b,?_,?_,?_⟩
  · simp [a]
  · have hsq := Real.sq_sqrt hnon
    simp [Fin.sum_univ_two,b, Complex.normSq_apply]
    simp only [Complex.normSq_apply] at hsq
    nlinarith [hsq]
  · simp [a,b]

/-- Normalized Gram data satisfying the recovered-edge connectivity
    hypothesis have exactly the two-half coherence form. -/
theorem gram_two_half_coherence {X E : Type*} [Fintype E]
    (row : X → E → ℂ) (edge : X → X → Prop) (label : X → Bool)
    (hn : ∀ x, ∑ e, Complex.normSq (row x e) = 1)
    (he : ∀ x y, edge x y →
      ∑ e, (row x e * star (row y e)).re = 1)
    (repr : Bool → X)
    (hc : ∀ x, Relation.ReflTransGen edge (repr (label x)) x) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      ∀ x y, (∑ e, row x e * star (row y e)) =
        if label x = label y then 1 else if label x = false then z else star z := by
  classical
  obtain ⟨v,hv,hr⟩ := gram_rows_two_halves row edge label hn he repr hc
  let z := ∑ e, v false e * star (v true e)
  refine ⟨z,unit_gram_inner_le _ _ (hv false) (hv true),?_⟩
  intro x y
  rw [hr x,hr y]
  have hd (b : Bool) : (∑ e, v b e * star (v b e)) = (1 : ℂ) := by
    have ht (e : E) : v b e * star (v b e) = (Complex.normSq (v b e) : ℂ) := by
      rw [mul_comm]
      exact Complex.normSq_eq_conj_mul_self.symm
    simp_rw [ht]
    rw [← Complex.ofReal_sum,hv b]
    norm_num
  cases hx : label x <;> cases hy : label y
  · simpa using hd false
  · simp [z]
  · simp only [Bool.true_eq_false,ite_false]
    simp [z,star_sum,star_mul]
  · simpa using hd true

end Nightfall.Recoverability
