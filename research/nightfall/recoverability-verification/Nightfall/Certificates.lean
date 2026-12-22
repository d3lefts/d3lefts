import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Nightfall.AlgebraicLift

open scoped BigOperators
namespace Nightfall.Recoverability

/-- Equality observations with a charge only on the vanishing branch. -/
inductive EqualityTree (X R V : Type*) where
  | leaf : V → EqualityTree X R V
  | query : (X → R) → EqualityTree X R V → EqualityTree X R V → EqualityTree X R V

def EqualityTree.run {X R V : Type*} [Zero R] [DecidableEq R] (x : X) :
    EqualityTree X R V → V × ℕ
  | .leaf v => (v,0)
  | .query f left right =>
    if f x = 0 then let v := left.run x; (v.1,v.2+1) else right.run x

def EqualityTree.tests {X R V : Type*} :
    EqualityTree X R V → List (X → R)
  | .leaf _ => []
  | .query f l r => f :: l.tests ++ r.tests

theorem same_answers_same_leaf {X R V : Type*} [Zero R] [DecidableEq R]
    (T : EqualityTree X R V) (x y : X)
    (h : ∀ f ∈ T.tests, f x = 0 ↔ f y = 0) : T.run x = T.run y := by
  induction T with
  | leaf v => rfl
  | query f l r il ir =>
    have hf := h f (by simp [EqualityTree.tests])
    have hl := il (fun g hg => h g (by simp [EqualityTree.tests, hg]))
    have hr := ir (fun g hg => h g (by simp [EqualityTree.tests, hg]))
    by_cases hx : f x = 0
    · simp [EqualityTree.run, hx, hf.mp hx, hl]
    · have hy : f y ≠ 0 := fun e => hx (hf.mpr e)
      simp [EqualityTree.run, hx, hy, hr]

/-- Scan the threshold predicates H_0,...,H_(m-1). The first vanishing
    answer terminates. The all-nonzero leaf returns the cap. -/
def thresholdScan {X R : Type*} (f : ℕ → X → R) (offset : ℕ) :
    ℕ → EqualityTree X R ℕ
  | 0 => .leaf offset
  | k+1 => .query (f offset) (.leaf offset) (thresholdScan f (offset+1) k)

theorem thresholdScan_charge {X R : Type*} [Zero R] [DecidableEq R]
    (f : ℕ → X → R) (x : X) (offset k : ℕ) :
    ((thresholdScan f offset k).run x).2 ≤ 1 := by
  induction k generalizing offset with
  | zero => simp [thresholdScan, EqualityTree.run]
  | succ k ih =>
    by_cases h : f offset x = 0
    · simp [thresholdScan, EqualityTree.run, h]
    · simpa [thresholdScan, EqualityTree.run, h] using ih (offset+1)

theorem thresholdScan_correct {X R : Type*} [Zero R] [DecidableEq R]
    (f : ℕ → X → R) (x : X) (offset k d : ℕ)
    (h : ∀ j, offset ≤ j → j < offset+k → (f j x = 0 ↔ d ≤ j)) :
    ((thresholdScan f offset k).run x).1 = min (max offset d) (offset+k) := by
  induction k generalizing offset with
  | zero => simp [thresholdScan, EqualityTree.run]
  | succ k ih =>
    have h0 := h offset le_rfl (by omega)
    by_cases he : f offset x = 0
    · have hle := h0.mp he
      simp [thresholdScan, EqualityTree.run, he, max_eq_left hle]
    · have hd : offset < d := by
        by_contra hn
        exact he (h0.mpr (by omega))
      rw [show ((thresholdScan f offset (k+1)).run x).1 =
        ((thresholdScan f (offset+1) k).run x).1 by simp [thresholdScan, EqualityTree.run, he]]
      rw [ih (offset+1) (fun j hj hj' => h j (by omega) (by omega))]
      have hd' : offset+1 ≤ d := by omega
      rw [max_eq_right hd.le, max_eq_right hd']
      congr 1
      omega

/-- A finite list of affine queries in two coordinates cannot distinguish
    a parabola from its complement. The argument uses two finite root sets
    rather than a topological assumption about trees. -/
structure Affine2 (K : Type*) where
  a : K
  b : K
  c : K

def Affine2.eval {K : Type*} [Field K] (f : Affine2 K) (z : K × K) : K :=
  f.a*z.1 + f.b*z.2 + f.c

noncomputable def Affine2.restrictParabola {K : Type*} [Field K] (f : Affine2 K) : Polynomial K :=
  Polynomial.C f.a * Polynomial.X +
    Polynomial.C f.b * Polynomial.X^2 + Polynomial.C f.c

theorem Affine2.eval_parabola {K : Type*} [Field K] (f : Affine2 K) (x : K) :
    f.restrictParabola.eval x = f.eval (x,x^2) := by
  simp [Affine2.restrictParabola, Affine2.eval]

theorem Affine2.restrict_zero {K : Type*} [Field K] (f : Affine2 K)
    (h : f.restrictParabola = 0) : ∀ z, f.eval z = 0 := by
  have hc := congrArg (fun p : Polynomial K => p.coeff 0) h
  have ha := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hb := congrArg (fun p : Polynomial K => p.coeff 2) h
  have hc' : f.c = 0 := by simpa [Affine2.restrictParabola, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
  have ha' : f.a = 0 := by simpa [Affine2.restrictParabola, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using ha
  have hb' : f.b = 0 := by simpa [Affine2.restrictParabola, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hb
  intro z
  simp [Affine2.eval, ha',hb',hc']

theorem parabola_finite_tests {K J : Type*} [Field K] [Infinite K] [Fintype J]
    (f : J → Affine2 K) :
    ∃ x y : K, y ≠ x^2 ∧
      ∀ j, (f j).eval (x,x^2) = 0 ↔ (f j).eval (x,y) = 0 := by
  classical
  let badX : Finset K := Finset.univ.biUnion (fun j : J => (f j).restrictParabola.roots.toFinset)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset badX
  have hnonzero (j : J) (hj : (f j).restrictParabola ≠ 0) :
      (f j).eval (x,x^2) ≠ 0 := by
    intro h
    apply hx
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hj).mpr (by
        rw [Polynomial.IsRoot, Affine2.eval_parabola]
        exact h))⟩
  let badY : Finset K := insert (x^2) (Finset.univ.image
    (fun j : J => -((f j).a*x+(f j).c)/(f j).b))
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset badY
  refine ⟨x,y,fun e => hy (by simp [badY,e]),?_⟩
  intro j
  by_cases hj : (f j).restrictParabola = 0
  · simp [Affine2.restrict_zero _ hj]
  · have h0 := hnonzero j hj
    have h1 : (f j).eval (x,y) ≠ 0 := by
      intro he
      by_cases hb : (f j).b = 0
      · apply h0
        simpa [Affine2.eval,hb] using he
      · apply hy
        have ey : y = -((f j).a*x+(f j).c)/(f j).b := by
          apply (eq_div_iff hb).mpr
          unfold Affine2.eval at he
          linear_combination he
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,ey.symm⟩)
    simp [h0,h1]

end Nightfall.Recoverability

namespace Nightfall.Recoverability

/-- Every finite adaptive affine equality tree has a false positive or false
    negative for parabola recognition over an infinite field. -/
theorem no_finite_affine_tree_parabola {K : Type*} [Field K] [Infinite K]
    [DecidableEq K] (T : EqualityTree (K × K) K Bool)
    (ha : ∀ q ∈ T.tests, ∃ f : Affine2 K, q = f.eval) :
    ¬ (∀ z : K × K, (T.run z).1 = true ↔ z.2 = z.1^2) := by
  classical
  let F : Fin T.tests.length → Affine2 K :=
    fun i => Classical.choose (ha _ (List.get_mem T.tests i))
  have hF (i : Fin T.tests.length) : T.tests.get i = (F i).eval :=
    Classical.choose_spec (ha _ (List.get_mem T.tests i))
  obtain ⟨x,y,hne,hs⟩ := parabola_finite_tests F
  have hsame : T.run (x,x^2) = T.run (x,y) := by
    apply same_answers_same_leaf
    intro q hq
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hq
    rw [← hi, hF i]
    exact hs i
  intro hc
  have hyes := (hc (x,x^2)).mpr rfl
  have hno : (T.run (x,y)).1 = true := (congrArg Prod.fst hsame).symm.trans hyes
  exact hne ((hc (x,y)).mp hno)

end Nightfall.Recoverability

namespace Nightfall.Recoverability

def EqualityTree.rightmost {X R V : Type*} : EqualityTree X R V → V
  | .leaf v => v
  | .query _ _ right => right.rightmost

/-- The all-nonzero transcript has a unique output. This proves a
    one-charge lower bound for any nonconstant output specification,
    independently of the allowed class of scalar tests. -/
theorem zero_charge_rightmost {X R V : Type*} [Zero R] [DecidableEq R]
    (T : EqualityTree X R V) (x : X) (h : (T.run x).2 = 0) :
    (T.run x).1 = T.rightmost := by
  induction T with
  | leaf v => rfl
  | query f l r hl hr =>
    by_cases he : f x = 0
    · simp [EqualityTree.run,he] at h
    · have h' : (r.run x).2 = 0 := by simpa [EqualityTree.run,he] using h
      simpa [EqualityTree.run,EqualityTree.rightmost,he] using hr h'

theorem nonconstant_output_charge {X R V : Type*} [Zero R] [DecidableEq R]
    (T : EqualityTree X R V) (x y : X) (h : (T.run x).1 ≠ (T.run y).1) :
    1 ≤ (T.run x).2 ∨ 1 ≤ (T.run y).2 := by
  by_contra hn
  have hx : (T.run x).2 = 0 := by omega
  have hy : (T.run y).2 = 0 := by omega
  exact h ((zero_charge_rightmost T x hx).trans (zero_charge_rightmost T y hy).symm)

end Nightfall.Recoverability
