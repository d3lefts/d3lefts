import ProductRowBound
import LatentProductInterpolationDegree
import StrongMarkovPathStability

namespace Nightfall.GEv6.LatentProjection
open Finset Polynomial
open Nightfall.ProductSpace.RowBound
open Nightfall.LatentProductInterpolationDegree
open Nightfall.BiasFreeMarkov
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def affineRows (p q : I → A → ℝ) (t : ℝ) (i : I) (a : A) : ℝ :=
  p i a + (q i a-p i a)*t

def productExpectation (p : I → A → ℝ) (g : (I → A) → ℝ) : ℝ :=
  ∑ x, g x * ∏ i, p i (x i)

theorem sparse_expectation_eval (terms : Finset B) (support : B → Finset I)
    (assignment : B → I → A) (coeff : B → ℝ) (g : (I → A) → ℝ)
    (hg : ∀ x, g x = ∑ k ∈ terms, coeff k * indMono (support k) (assignment k) x)
    (p q : I → A → ℝ) (t : ℝ) (ht : ∀ i, ∑ a, affineRows p q t i a = 1) :
    (sparseExpectationPoly terms support assignment coeff p q).eval t =
      productExpectation (affineRows p q t) g := by
  unfold sparseExpectationPoly interactionPoly productExpectation
  change (Polynomial.evalRingHom t) (∑ k ∈ terms, Polynomial.C (coeff k) *
    ∏ i ∈ support k, affineMarginal p q i (assignment k i)) = _
  simp only [map_sum, map_prod, map_mul, Polynomial.evalRingHom_apply,
    Polynomial.eval_C, affineMarginal_eval]
  symm
  simp_rw [hg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, sum_indMono_mul_prod _ ht]
  change coeff k * (∏ i ∈ support k, affineRows p q t i (assignment k i)) =
    (Polynomial.C (coeff k)).eval t * (∏ i ∈ support k, (affineMarginal p q i (assignment k i)).eval t)
  rw [Polynomial.eval_C]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => (affineMarginal_eval p q i (assignment k i) t).symm)

/-- An actual product-expectation path. The parameter t=1 is the rho law;
t=0 is a diagonal law in the switching application. -/
theorem sparse_expectation_small_switch (terms : Finset B) (support : B → Finset I)
    (assignment : B → I → A) (coeff : B → ℝ) (g : (I → A) → ℝ)
    (hg : ∀ x, g x = ∑ k ∈ terms, coeff k * indMono (support k) (assignment k) x)
    (d : ℕ) (hdeg : ∀ k ∈ terms, (support k).card ≤ d)
    (p q : I → A → ℝ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) (1/η), ∀ i a, 0 ≤ affineRows p q t i a)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) (1/η), ∀ i, ∑ a, affineRows p q t i a = 1)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |productExpectation q g - productExpectation p g| ≤ 2*(d:ℝ)^2*η := by
  let P := sparseExpectationPoly terms support assignment coeff p q
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/η) := ⟨le_rfl, by positivity⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) (1/η) := ⟨by norm_num, (le_div_iff₀ hη).2 (by simpa)⟩
  have hr : ∀ t ∈ Set.Icc (0:ℝ) (1/η), 0 ≤ P.eval t ∧ P.eval t ≤ 1 := by
    intro t ht
    rw [sparse_expectation_eval _ _ _ _ g hg p q t (hs t ht)]
    unfold productExpectation
    have hm (x : I → A) : 0 ≤ ∏ i, affineRows p q t i (x i) :=
      Finset.prod_nonneg fun i _ => hp t ht i (x i)
    refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (hb x).1 (hm x)), ?_⟩
    calc
      _ ≤ ∑ x : I → A, ∏ i, affineRows p q t i (x i) :=
        Finset.sum_le_sum fun x _ => by simpa using mul_le_mul_of_nonneg_right (hb x).2 (hm x)
      _ = 1 := sum_prod_eq_one _ (hs t ht)
  have h := markov_path_stability P d η hη hη1
    (sparseExpectationPoly_natDegree_le _ _ _ _ _ _ _ hdeg) hr
  have hf0 : affineRows p q 0 = p := by funext i a; simp [affineRows]
  have hf1 : affineRows p q 1 = q := by funext i a; unfold affineRows; ring
  rw [sparse_expectation_eval _ _ _ _ g hg p q 1 (hs 1 h1),
    sparse_expectation_eval _ _ _ _ g hg p q 0 (hs 0 h0), hf1, hf0] at h
  exact h

end
end Nightfall.GEv6.LatentProjection
