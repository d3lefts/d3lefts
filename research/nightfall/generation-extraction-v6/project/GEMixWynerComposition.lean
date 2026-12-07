import GEMixDecodedReadTree
import Route1WynerGeneral

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.Route1Polylog
open Nightfall.ProductSpace.Simulation Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence Nightfall.ProductSpace.RowBound
open Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compressed_sign_effect_degree (pw : ι → ℝ) (M : ι → ι → ℂ) :
    HasProdDegreeLE (fun z : ι → Bool => accept (gram pw M) (fun a => zr (z a))) 2 := by
  let F (c : ι × ι) (z : ι → Bool) := zr (z c.1) * zr (z c.2) * (gram pw M c.1 c.2).re
  have hF : (fun z : ι → Bool => accept (gram pw M) (fun a => zr (z a))) =
      (fun z : ι → Bool => ∑ c : ι × ι, F c z) := by
    funext z
    exact (Fintype.sum_prod_type (fun c : ι × ι => F c z)).symm
  rw [hF]
  apply deg_of_terms F (fun c : ι × ι => {c.1, c.2})
  · intro c
    exact Or.inl Finset.card_le_two
  · intro c x y hxy
    dsimp [F]
    rw [hxy c.1 (by simp), hxy c.2 (by simp)]

def clipUnit (x : ℝ) : ℝ := max 0 (min 1 x)

def boundedClippedTree : ℕ → DTree ι Bool → ReadTree ι Bool
  | _, .leaf v _ => .stop (clipUnit v)
  | 0, .node _ _ => .stop 0
  | k+1, .node i next => .read i (fun b => boundedClippedTree k (next b))

theorem bounded_clipped_tree_fits (k : ℕ) (r : DTree ι Bool) :
    Fits k (boundedClippedTree k r) := by
  induction k generalizing r with
  | zero => cases r <;> trivial
  | succ k ih =>
    cases r with
    | leaf => trivial
    | node i next => exact fun b => ih (next b)

theorem bounded_clipped_tree_evaluates (r : DTree ι Bool) (x : ι → Bool) :
    ∀ k, r.queries x ≤ k →
      evaluateSignTree x (boundedClippedTree k r) = clipUnit (r.eval x) := by
  induction r with
  | leaf v b => intro k _; cases k <;> rfl
  | node i next ih =>
    intro k hk
    cases k with
    | zero =>
      change (next (x i)).queries x + 1 ≤ 0 at hk
      omega
    | succ k =>
      change (next (x i)).queries x + 1 ≤ k+1 at hk
      exact ih (x i) k (by omega)

theorem clipped_squared_loss_le (f g e : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (he : 0 ≤ e) :
    (f - clipUnit g)^2 ≤ e^2 + (if e < |f-g| then 1 else 0) := by
  have hc0 : 0 ≤ clipUnit g := le_max_left _ _
  have hc1 : clipUnit g ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hcabs : |f - clipUnit g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hb : e < |f-g|
  · rw [if_pos hb]
    have h := pow_le_pow_left₀ (abs_nonneg _) hcabs (2 : ℕ)
    rw [sq_abs] at h
    nlinarith [sq_nonneg e]
  · rw [if_neg hb, add_zero, ← sq_abs (f - clipUnit g)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    apply le_trans _ (le_of_not_gt hb)
    unfold clipUnit
    by_cases hg0 : g < 0
    · rw [min_eq_right (by linarith), max_eq_left hg0.le,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · by_cases hg1 : 1 < g
      · rw [min_eq_left hg1.le, max_eq_right (by norm_num),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right (le_of_not_gt hg1), max_eq_right (le_of_not_gt hg0)]

/-- A polynomial lower bound on the explicit d=2 scheduler constant, using
only 0<τ≤1. This avoids real fractional powers in the query budget. -/
theorem quadratic_gamma_lower (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    gam 2 1 * τ^3 ≤ gam 2 τ := by
  have hγ := gam_pos 2 τ hτ
  have hγ0 := gam_pos 2 1 (by norm_num : (0 : ℝ) < 1)
  have hF (u : ℝ) (hu : 0 ≤ u) :
      (gam 2 u)^2 = 3 * u^5 / (12500 * (Real.pi ^ 2 * (((2 : ℕ) : ℝ) + 1)^2)^6) := by
    unfold gam
    exact Real.sq_sqrt (by positivity)
  have hpow : τ^6 ≤ τ^5 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have hsq : (gam 2 1 * τ^3)^2 ≤ (gam 2 τ)^2 := by
    let C : ℝ := 12500 * (Real.pi ^ 2 * (((2 : ℕ) : ℝ) + 1)^2)^6
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = 3 * τ^6 / C := by
        rw [mul_pow, hF 1 (by norm_num)]
        dsimp [C]
        ring
      _ ≤ 3 * τ^5 / C := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) hC
      _ = _ := (hF τ hτ.le).symm
  exact le_of_not_gt fun h => (not_lt_of_ge hsq) (pow_lt_pow_left₀ h hγ.le two_ne_zero)

end
end Nightfall.GEv6.Mix
