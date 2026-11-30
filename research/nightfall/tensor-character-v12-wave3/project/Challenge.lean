import Models

namespace Nightfall.TensorCharacterV12.Wave3
open Finset Polynomial
set_option maxHeartbeats 8000000
theorem log_derivative_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (PowerSeries.logOf f)*f = PowerSeries.derivative f := by sorry

theorem log_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.logOf (f*g) = PowerSeries.logOf f + PowerSeries.logOf g := by sorry

theorem log_coeff_split {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) (phi : R →+ ℚ)
    (hF : phi (PowerSeries.coeff n (PowerSeries.logOf f)) = 0)
    (hG : phi (PowerSeries.coeff n (PowerSeries.logOf g)) = 0) :
    phi (PowerSeries.coeff n (PowerSeries.logOf (f*g))) = 0 := by sorry

theorem affine_degree (u v : ℝ) : (affine u v).natDegree ≤ 1 := by sorry

theorem blockPath_degree {A B : Type*} [DecidableEq B]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (u v : A → B → ℝ) (h : ℕ) (hs : ∀ a ∈ terms, (active a).card ≤ h) :
    (blockPath terms active c u v).natDegree ≤ h := by sorry

theorem blockPath_derivative {A B : Type*} [DecidableEq B]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (u v : A → B → ℝ) :
    (Polynomial.derivative (blockPath terms active c u v)).eval 0 =
      ∑ a ∈ terms, c a * ∑ b ∈ active a, (v a b-u a b) *
        ∏ j ∈ (active a).erase b, u a j := by sorry

theorem blockPath_eval {A B : Type*} (terms : Finset A)
    (active : A → Finset B) (c : A → ℝ) (u v : A → B → ℝ) (t : ℝ) :
    (blockPath terms active c u v).eval t =
      ∑ a ∈ terms, c a * ∏ b ∈ active a, ((1-t)*u a b+t*v a b) := by sorry

theorem product_expectation {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X]
    (S : Finset B) (p f : B → X → ℝ) (hp : ∀ b, ∑ y, p b y = 1) :
    (∑ z : B → X, (∏ b, p b (z b))*(∏ b ∈ S, f b (z b))) =
      ∏ b ∈ S, ∑ y, p b y*f b y := by sorry

theorem stochastic_path_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M t : ℝ)
    (hT : ∀ b y, 0 ≤ T b y) (h1 : ∀ b, ∑ y,T b y = 1)
    (h0 : 0 ≤ t) (ht : t ≤ 1)
    (hbound : ∀ z, |blockValue terms active c f z| ≤ M) :
    |(blockPath terms active c (fun a b => f a b (x b))
      (fun a b => ∑ y,T b y*f a b y)).eval t| ≤ M := by sorry

theorem unit_endpoint_markov (P : Polynomial ℝ) (n : ℕ)
    (hdeg : P.degree ≤ n)
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |(Polynomial.derivative P).eval 1| ≤ (n : ℝ)^2 := by sorry

theorem markov_zero (P : Polynomial ℝ) (d : ℕ) (M : ℝ)
    (hM : 0 < M) (hdeg : P.natDegree ≤ d)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t| ≤ M) :
    |(Polynomial.derivative P).eval 0| ≤ 2*(d : ℝ)^2*M := by sorry

theorem stochastic_derivative_bound {A B X : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    (terms : Finset A) (active : A → Finset B) (c : A → ℝ)
    (f : A → B → X → ℝ) (x : B → X) (T : B → X → ℝ) (M : ℝ) (d : ℕ)
    (hM : 0 < M) (hd : ∀ a ∈ terms,(active a).card ≤ d)
    (hT : ∀ b y,0 ≤ T b y) (h1 : ∀ b,∑ y,T b y = 1)
    (hbound : ∀ z,|blockValue terms active c f z| ≤ M) :
    |∑ a ∈ terms, c a * ∑ b ∈ active a,
      ((∑ y,T b y*f a b y)-f a b (x b)) *
      ∏ j ∈ (active a).erase b,f a j (x j)| ≤ 2*(d:ℝ)^2*M := by sorry

theorem signed_block_bound (a M : ℝ) (d : ℕ) (p n : ℝ)
    (ha : 0 ≤ a) (hp : |p| ≤ 2*(d:ℝ)^2*M)
    (hn : |n| ≤ 2*(d:ℝ)^2*M) :
    |(a/2)*(p-n)| ≤ 2*(d:ℝ)^2*a*M := by sorry

theorem fourth_moment_step (r : ℕ) (a b A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A ≤ 9^(r+1)*a^2) (hB : B ≤ 9^r*b^2)
    (hC : C ≤ 3*9^r*a*b) :
    A+6*C+B ≤ 9^(r+1)*(a+b)^2 := by sorry

theorem root_influence_from_moments (a b c : ℝ) (r : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hCS : a^3 ≤ b^2*c) (hfour : c ≤ 9^r*a^2) :
    Real.sqrt a ≤ 3^r*b := by sorry

end Nightfall.TensorCharacterV12.Wave3
