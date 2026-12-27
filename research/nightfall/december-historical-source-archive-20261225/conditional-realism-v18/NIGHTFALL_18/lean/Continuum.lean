import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Algebraic steps in the continuum construction and its state obstruction.
The variational partition lemma and the test-space estimates are proved on paper. -/
namespace Continuum

section Word
variable {R : Type*} [Ring R]

def insertBracket (x : R) : List R → R
| [] => 0
| y :: ys => (x*y-y*x)*ys.prod + y*insertBracket x ys

theorem wordAction (x : R) (ys : List R) :
    x*ys.prod - ys.prod*x = insertBracket x ys := by
  induction ys with
  | nil => simp [insertBracket]
  | cons y ys ih =>
    rw [List.prod_cons, insertBracket, ← ih, sub_mul, mul_sub]
    simp only [mul_assoc]
    abel

end Word

section Actions
variable {W E : Type*} [AddCommGroup W] [Module ℝ W]
variable (b : W →ₗ[ℝ] W →ₗ[ℝ] W)
variable (jac : ∀ x y z, b (b x y) z = b x (b y z) - b y (b x z))
variable (q p : E → W) (A : E → E) (X P : W)
variable (xq : ∀ f, b X (q f) = 0) (xp : ∀ f, b X (p f) = q (A f))
variable (pq : ∀ f, b P (q f) = -p f) (pp : ∀ f, b P (p f) = 0)
include jac xq xp pq pp

theorem diagonal (f : E) :
    b (b X P) (q f) = -q (A f) ∧ b (b X P) (p f) = p (A f) := by
  constructor
  · rw [jac, pq, xq, map_zero, map_neg, xp, sub_zero]
  · rw [jac, pp, map_zero, xp, pq, zero_sub, neg_neg]

theorem allOrders (n : ℕ) :
    ∃ Y, ∀ f, b Y (q f) = 0 ∧ b Y (p f) = q (A^[n+1] f) := by
  have d := diagonal b jac q p A X P xq xp pq pp
  induction n with
  | zero => exact ⟨X, fun f => ⟨xq f, by simpa using xp f⟩⟩
  | succ n ih =>
    obtain ⟨Y, h⟩ := ih
    refine ⟨(-1/2 : ℝ) • b (b X P) Y, fun f => ?_⟩
    constructor
    · rw [map_smul, LinearMap.smul_apply, jac, (h f).1, map_zero,
          (d f).1, map_neg, (h (A f)).1, neg_zero, sub_zero, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, jac, (h f).2, (d _).1, (d f).2,
          (h (A f)).2, ← Function.iterate_succ_apply' A (n+1) f, ← Function.iterate_succ_apply A (n+1) f]
      module

end Actions

/-- Four corners transfer a rectangular sublevel estimate to increments. -/
theorem fourCorners (a b c d m : ℝ)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) (hd : |d| ≤ m) :
    |a - b - c + d| ≤ 4*m := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Once the uniform order and the momentum order are fixed, choose
r = m+b+1 in the oscillatory estimate. C may depend on this r. -/
theorem orderContradiction (m b : ℕ) (c C : ℝ) (hc : 0 < c)
    (h : ∀ n : ℕ, 1 ≤ n →
      c * (n:ℝ)^(2*(m+b+1)) ≤ C * (n:ℝ)^(m+(m+b+1)+b)) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (C / c))
  have hn1 : 1 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnat : 1 < n := by exact_mod_cast hn1
  have gt : C < (n:ℝ)*c := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have bad := h n hnat.le
  have e : 2*(m+b+1) = m+(m+b+1)+b+1 := by omega
  rw [e, pow_succ] at bad
  have dp : 0 < (n:ℝ)^(m+(m+b+1)+b) := by positivity
  have hgt := mul_lt_mul_of_pos_right gt dp
  linarith

/-- Abstract form of the common-order estimate. The increasing test norms
supply a base of boxes, and the product of the test spaces is Baire. -/
theorem commonOrder {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [BaireSpace (E × E)]
    (p : ℕ → E → ℝ)
    (pz : ∀ m, p m 0 = 0)
    (pp : ∀ m x, x ≠ 0 → 0 < p m x)
    (ps : ∀ m (r : ℝ) x, p m (r • x) = |r| * p m x)
    (base : ∀ (U : Set (E × E)), IsOpen U → ∀ a b, (a,b) ∈ U →
      ∃ m ε, 0 < ε ∧ ∀ f g, p m f ≤ ε → p m g ≤ ε → (a+f,b+g) ∈ U)
    (B : ℕ → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (cont : ∀ j, Continuous (fun x : E × E => B j x.1 x.2))
    (bd : ∀ f g, ∃ C : ℝ, ∀ j, |B j f g| ≤ C) :
    ∃ m C, ∀ j f g, |B j f g| ≤ C * p m f * p m g := by
  let S : ℕ → Set (E × E) :=
    fun n => ⋂ j, {x : E × E | |B j x.1 x.2| ≤ (n:ℝ)}
  have hc : ∀ n, IsClosed (S n) := fun _ =>
    isClosed_iInter fun j => isClosed_le (cont j).abs continuous_const
  have cover : (⋃ n, S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨f,g⟩
    obtain ⟨C,hC⟩ := bd f g
    obtain ⟨n,hn⟩ := exists_nat_gt C
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr fun j => (hC j).trans hn.le⟩
  obtain ⟨n,⟨a,b⟩,hab⟩ := nonempty_interior_of_iUnion_of_closed hc cover
  obtain ⟨m,ε,he,box⟩ := base (interior (S n)) isOpen_interior a b hab
  have small : ∀ j f g, p m f ≤ ε → p m g ≤ ε → |B j (a+f) (b+g)| ≤ (n:ℝ) := by
    intro j f g hf hg
    have h : (a+f,b+g) ∈ S n := interior_subset (box f g hf hg)
    exact Set.mem_iInter.mp h j
  have inc : ∀ j f g, p m f ≤ ε → p m g ≤ ε → |B j f g| ≤ 4*(n:ℝ) := by
    intro j f g hf hg
    have hz : p m 0 ≤ ε := by rw [pz]; exact he.le
    have h := fourCorners _ _ _ _ _ (small j f g hf hg)
      (small j f 0 hf hz) (small j 0 g hz hg) (small j 0 0 hz hz)
    simp only [add_zero, map_add, LinearMap.add_apply] at h
    convert h using 2
    ring
  refine ⟨m,4*(n:ℝ)/ε^2,?_⟩
  intro j f g
  by_cases h : f = 0
  · simp [h, pz]
  by_cases k : g = 0
  · simp [k, pz]
  have hf := pp m f h
  have hg := pp m g k
  have scale : ∀ x, 0 < p m x → p m ((ε / p m x) • x) ≤ ε := by
    intro x hx
    rw [ps,abs_of_pos (div_pos he hx),div_mul_cancel₀ _ hx.ne']
  have hfg := inc j _ _ (scale f hf) (scale g hg)
  rw [map_smul (B j), LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, abs_of_pos (div_pos he hf), abs_of_pos (div_pos he hg)] at hfg
  field_simp at hfg ⊢
  nlinarith


end Continuum

#print axioms Continuum.wordAction
#print axioms Continuum.diagonal
#print axioms Continuum.allOrders
#print axioms Continuum.fourCorners
#print axioms Continuum.orderContradiction
#print axioms Continuum.commonOrder
