import Mathlib

/-! Component proof kernels extracted from A Common Geometry v5.0 §7
and Arithmetic Spectral Transport v2 §§1–4, 6–7.
These do not formalize the ribbon graph model or Euclidean-lattice HN theory. -/
open scoped BigOperators
namespace Nightfall.WardSlopeCore

-- AST Theorem 1.1: scalar normalization step, after the column moment bound.
theorem source_chi_bound (e m : ℝ) (he : e < 1) (hm : 0 < m) :
    (e - (m - 1)^2) / m^2 ≤ e / (1 - e) := by
  apply (div_le_div_iff₀ (by positivity : 0 < m^2) (sub_pos.mpr he)).2
  nlinarith [sq_nonneg (m - (1 - e))]

-- AST Theorems 1.1–2.1: exact finite transport support inequality.
theorem finite_filtered_transport {S T : Type*} [Fintype S] [Fintype T]
    (π : S → T → ℝ) (X : S → ℝ) (Y : T → ℝ)
    (hn : ∀ a b, 0 ≤ π a b)
    (hs : ∀ a b, π a b ≠ 0 → Y b ≤ X a) :
    (∑ a, ∑ b, π a b * Y b) ≤ ∑ a, ∑ b, π a b * X a := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases hz : π a b = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hs a b hz) (hn a b)

-- AST Theorem 2.2: sharp weighted binary cost, exact completed-square identity.
-- a=r(1-r)/λ, b=q(1-q)/ν, x is the transported event mass.
theorem binary_cost_identity (a b r q x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x-r)^2/a + (q-x)^2/b - (q-r)^2/(a+b) =
    ((a+b)*x - (b*r+a*q))^2/(a*b*(a+b)) := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ne_of_gt ha, ne_of_gt hb, hab] <;> ring

theorem binary_cost_lower (a b r q x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (q-r)^2/(a+b) ≤ (x-r)^2/a + (q-x)^2/b := by
  have h := binary_cost_identity a b r q x ha hb
  have hn : 0 ≤ ((a+b)*x - (b*r+a*q))^2/(a*b*(a+b)) := by positivity
  linarith

theorem binary_cost_attained (a b r q : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let x := (b*r+a*q)/(a+b)
    (x-r)^2/a + (q-x)^2/b = (q-r)^2/(a+b) := by
  dsimp
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ne_of_gt ha, ne_of_gt hb, hab] <;> ring

-- AST Corollary 4.2: affine majorant for the uniform arithmetic allowance.
theorem square_root_affine (t : ℝ) (ht : 0 ≤ t) :
    (1 + Real.sqrt (1 + 4*t))/2 ≤ 9/8 + t/2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1+4*t by linarith)
  have hs := Real.sqrt_nonneg (1+4*t)
  by_contra h
  have hgt : 0 < Real.sqrt (1+4*t) - (t+5/4) := by linarith
  have hsum : 0 < Real.sqrt (1+4*t) + (t+5/4) := by linarith
  nlinarith [mul_pos hgt hsum, sq_nonneg (t-3/4)]

-- AST Theorem 7.1: clipping cost identity (the metric and HN inputs are separate).
theorem clipping_cost (x a w : ℝ) :
    x - min x (a+w) = max 0 (x-a-w) := by
  by_cases h : x ≤ a+w
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · have h' : a+w ≤ x := by linarith
    rw [min_eq_right h', max_eq_right (by linarith)]
    ring

-- CG Theorem 7.4: numerical grade implication of the face rank inequality.
theorem regular_grade_bound (u j L c : ℝ) (hc : 0 ≤ c)
    (hu : u ≤ L) (hj : j ≤ L-1) : u+c*j ≤ L+c*(L-1) := by
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hj)]

theorem regular_grade_equality (u j L c : ℝ) (hc : 0 < c)
    (hu : u ≤ L) (hj : j ≤ L-1) (h : u+c*j = L+c*(L-1)) :
    u = L ∧ j = L-1 := by
  have hmul := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hj)
  have hu' : u = L := by nlinarith
  have hj' : c*(j-(L-1)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hj' with hz | hz
  · exact False.elim ((ne_of_gt hc) hz)
  · exact ⟨hu', by linarith⟩

-- CG Theorems 7.2, 7.5: reciprocal local insertion identity.
theorem reciprocal_insertion (a b d z : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a-b = d*z) :
    (-1/a) - (-1/b) = d*((-1/a)*(-1/b)*z) := by
  field_simp [ha, hb]
  linarith

-- CG Theorem 7.15: exact cancellation of an odd summand under a sign pairing.
theorem odd_sum_cancel {I : Type*} [Fintype I]
    (σ : I ≃ I) (f : I → ℝ) (h : ∀ i, f (σ i) = - f i) :
    (∑ i, f i) = 0 := by
  have hs : (∑ i, f (σ i)) = ∑ i, f i := Equiv.sum_comp σ f
  simp_rw [h] at hs
  rw [Finset.sum_neg_distrib] at hs
  linarith

-- CG Proposition 7.8: exact numerical two-label divided-difference witness.
def h (x : ℚ) : ℚ := -1/x^3
def dd2 (x y : ℚ) : ℚ := if x=y then 3/x^4 else (h y-h x)/(y-x)
def dd3rep (x y : ℚ) : ℚ := if x=y then -6/x^5 else (dd2 x y-dd2 x x)/(y-x)
def propg (x y : ℚ) : ℚ := -1/dd2 x y
def tadpole2 (x : ℚ) : ℚ := dd3rep x 1 * propg x 1 + dd3rep x 2 * propg x 2
theorem connected_witness :
    tadpole2 1 = 31/7 ∧ tadpole2 2 = 25/14 ∧
    propg 1 1 * dd3rep 1 2 = 17/24 ∧
    propg 2 2 * dd3rep 2 1 = 11/3 ∧
    (17/24:ℚ)*tadpole2 1 + (11/3)*tadpole2 2 = 1627/168 := by
  norm_num [tadpole2, propg, dd3rep, dd2, h]

theorem connected_residual :
    let full : ℚ := -181/42 - 493/168 + 275/42 + 527/168 + 773/168
    tadpole2 1 - tadpole2 2 - (1-2)*full = 1627/168 ∧
    tadpole2 1 - tadpole2 2 ≠ (1-2)*full := by
  norm_num [tadpole2, propg, dd3rep, dd2, h]

end Nightfall.WardSlopeCore
