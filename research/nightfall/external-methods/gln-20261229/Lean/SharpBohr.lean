/- Adapted from GLN (Apache-2.0), commit 9924a353b78b2920c20fdf585ae0e302d6206451,
GaussianModel/Foundations/CostComplexityMeasures/ApproximateSpans/BohrTransference.lean.
NIGHTFALL's sharp central coefficient changes the final Fourier threshold.
Original source preserved in the pinned repository. -/
import SharpCos
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
noncomputable section
namespace Nightfall.GLN.Fourier
open Finset Real
open scoped BigOperators

def ofInt (R : Type*) [IntCast R] {ι : Type*} (v : ι → ℤ) : ι → R := fun i => v i
@[simp] theorem ofInt_apply (R : Type*) [IntCast R] {ι : Type*} (v : ι → ℤ) (i : ι) : ofInt R v i = (v i : R) := rfl

def Near {ι : Type*} (ε : ℝ) (F : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (F : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε


variable {ι α R K : Type*} [Fintype ι] [CommRing R] [Field K] {F : Finset (ι → ℤ)} {H H' m ε : ℝ}

def Hull (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0

lemma Hull.mono {T : ι → R} (h : Hull H F T) (hH : H' ≤ H) : Hull H' F T :=
  fun ℓ hℓ => h ℓ fun i => (hℓ i).trans hH

lemma Hull.comp {S : Type*} [CommRing S] {T : ι → R} (h : Hull H F T) (φ : R →+ S) :
    Hull H F fun i => φ (T i) := fun ℓ hℓ hF => by
  simpa only [← zsmul_eq_mul, map_sum, map_zsmul, map_zero] using congrArg φ (h ℓ hℓ hF)

def expTwoPiI₂ (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

lemma expTwoPiI_add₁₁ (x y : ℝ) : expTwoPiI₂ (x + y) = expTwoPiI₂ x * expTwoPiI₂ y := by
  simp only [expTwoPiI₂, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma expTwoPiI_zero₅ : expTwoPiI₂ 0 = 1 := by simp [expTwoPiI₂]

@[simp] lemma norm_expTwoPiI₉ (x : ℝ) : ‖expTwoPiI₂ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma expTwoPiI_sum₄ (s : Finset α) (x : α → ℝ) : expTwoPiI₂ (∑ i ∈ s, x i) = ∏ i ∈ s, expTwoPiI₂ (x i) := by
  induction s using Finset.cons_induction <;> simp [expTwoPiI_add₁₁, *]

lemma expTwoPiI_pow₂ (x : ℝ) (n : ℕ) : expTwoPiI₂ x ^ n = expTwoPiI₂ (n * x) := by
  simpa using (expTwoPiI_sum₄ (range n) fun _ => x).symm

lemma exponential_int (n : ℤ) : expTwoPiI₂ n = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I n, expTwoPiI₂]; congr 1; push_cast; ring

lemma integral_expTwoPiI₂ (n : ℤ) : ∫ t in (0 : ℝ)..1, expTwoPiI₂ (n * t) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  have e (t : ℝ) : expTwoPiI₂ (n * t) = Complex.exp (n * (2 * π * Complex.I) * t) := by
    rw [expTwoPiI₂]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex (by simp [h])]
  simp [Complex.exp_int_mul_two_pi_mul_I]

lemma norm_constant_le (s : Finset α) (c : α → ℂ) (n : α → ℤ) {B : ℝ}
    (h : ∀ t : ℝ, ‖∑ a ∈ s, c a * expTwoPiI₂ (n a * t)‖ ≤ B) : ‖∑ a ∈ s with n a = 0, c a‖ ≤ B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun t _ => h t
  rw [intervalIntegral.integral_finsetSum fun a _ =>
    Continuous.intervalIntegrable (by unfold expTwoPiI₂; fun_prop) _ _] at this
  simpa [intervalIntegral.integral_const_mul, integral_expTwoPiI₂, sum_filter] using this

lemma norm_mean_le (s : Finset α) (c : α → ℂ) (ℓ : α → ι → ℤ) {B : ℝ}
    (h : ∀ u ∈ Submodule.span ℝ (ofInt ℝ '' (F : Set (ι → ℤ))),
      ‖∑ a ∈ s, c a * expTwoPiI₂ (∑ i, ℓ a i * u i)‖ ≤ B) :
    ‖∑ a ∈ s with ∀ f ∈ F, ∑ i, ℓ a i * f i = 0, c a‖ ≤ B := by
  induction F using Finset.cons_induction generalizing s with
  | empty => simpa using h
  | cons f F hf ih =>
    convert ih {a ∈ s | ∑ i, ℓ a i * f i = 0} (fun u hu => norm_constant_le _ _ _ fun t => ?_)
      using 3
    · ext; simp [and_assoc]
    convert h (u + t • ofInt ℝ f) (add_mem (Submodule.span_mono (Set.image_mono (by simp)) hu)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, by simp, rfl⟩))) using 3 with a
    rw [mul_assoc, ← expTwoPiI_add₁₁]; congr 2
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp; ring

lemma norm_wave_add_one_sq_le (x : ℝ) : ‖expTwoPiI₂ x + 1‖ ^ 2 ≤ 4 * exp (-(π^2 * (x - round x) ^ 2)) := by
  have e : expTwoPiI₂ x = expTwoPiI₂ (x - round x) := by
    conv_lhs => rw [← sub_add_cancel x (round x), expTwoPiI_add₁₁, exponential_int, mul_one]
  have h := abs_sub_round x
  rw [e]; generalize x - round x = y at h
  have hangle : |π*y| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]; nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hc := cos_sq_le_exp_neg_sq hangle
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [expTwoPiI₂, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  rw [show 2*π*y = 2*(π*y) by ring]
  rw [show -(π*y)^2 = -(π^2*y^2) by ring] at hc
  nlinarith [sin_sq_add_cos_sq (2*(π*y)), cos_two_mul (π*y)]

lemma Hull.near_sharp {x : ι → ℝ} {n : ℕ} (h : Hull n F x) (hε : 0 ≤ ε)
    (hcentral : (4 : ℝ) ^ n ≤ (2 * Real.sqrt (n : ℝ)) * ((2*n).choose n : ℝ))
    (hn : (2 * Real.sqrt (n : ℝ)) ^ Fintype.card ι < exp (π^2 * ε ^ 2) ^ n) :
    ∃ Z : ι → ℤ, Near ε F (x - ofInt ℝ Z) := by
  classical
  by_contra! hZ
  let s := Fintype.piFinset fun _ : ι => range (2 * n + 1)
  let w (a : ι → ℕ) : ℕ := ∏ i, (2 * n).choose (a i)
  let ℓ (a : ι → ℕ) (i : ι) : ℤ := n - a i
  have key := norm_mean_le (F := F) s (fun a => w a * expTwoPiI₂ (-∑ i, ℓ a i * x i)) ℓ
    (B := (4 ^ Fintype.card ι * exp (-(π^2 * ε ^ 2))) ^ n) fun u hu => by
      obtain ⟨i, hi⟩ : ∃ i, ε < |x i - u i - round (x i - u i)| := by
        by_contra! h
        exact hZ (fun i => round (x i - u i)) ⟨u, hu, fun i => by simpa [sub_right_comm] using h i⟩
      have e : ∑ a ∈ s, w a * expTwoPiI₂ (-∑ i, ℓ a i * x i) * expTwoPiI₂ (∑ i, ℓ a i * u i) =
          ∏ i, (expTwoPiI₂ (x i - u i) + 1) ^ (2 * n) * expTwoPiI₂ (-(n * (x i - u i))) := by
        simp only [add_pow, sum_mul, prod_univ_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [w, Nat.cast_prod, ← sum_neg_distrib, expTwoPiI_sum₄, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, mul_comm (_ ^ _), expTwoPiI_pow₂, mul_assoc, mul_assoc, ← expTwoPiI_add₁₁,
          ← expTwoPiI_add₁₁]
        congr 2; simp [ℓ]; ring
      simp only [e, norm_prod, norm_mul, norm_expTwoPiI₉, mul_one, norm_pow, pow_mul]
      rw [prod_pow]
      gcongr
      refine le_trans (b := ∏ i, 4 * exp (-(π^2 * (x i - u i - round (x i - u i)) ^ 2)))
        (by gcongr; exact norm_wave_add_one_sq_le _) ?_
      rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, sum_neg_distrib, ← mul_sum]
      gcongr
      refine le_trans ?_ (single_le_sum (fun i _ => sq_nonneg _) (mem_univ i))
      rw [← sq_abs (_ - _)]; gcongr
  rw [sum_congr rfl (g := fun a => (w a : ℂ)) fun a ha => by
    simp only [mem_filter, s, Fintype.mem_piFinset, mem_range] at ha
    rw [h (ℓ a) (fun i => ?_) ha.2]; simp
    have : |ℓ a i| ≤ n := by have := ha.1 i; simp only [ℓ, abs_le]; omega
    exact_mod_cast this, ← Nat.cast_sum, Complex.norm_natCast] at key
  have h1 : ((2 * n).choose n : ℝ) ^ Fintype.card ι ≤
      (4 ^ Fintype.card ι * exp (-(π^2 * ε ^ 2))) ^ n := by
    refine le_trans ?_ key
    rw [← Nat.cast_pow, Nat.cast_le]
    refine le_trans (by simp [w]) (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (a := fun _ => n) ?_)
    simp [s, ℓ]; omega
  have h2 := hcentral
  refine lt_irrefl (((4 : ℝ) ^ n) ^ Fintype.card ι) ?_
  calc _ ≤ (2 * Real.sqrt (n : ℝ)) ^ Fintype.card ι * ((2 * n).choose n : ℝ) ^ Fintype.card ι := by
        rw [← mul_pow]; gcongr
    _ ≤ (2 * Real.sqrt (n : ℝ)) ^ Fintype.card ι * (4 ^ Fintype.card ι * exp (-(π^2 * ε ^ 2))) ^ n := by gcongr
    _ < exp (π^2 * ε ^ 2) ^ n * (4 ^ Fintype.card ι * exp (-(π^2 * ε ^ 2))) ^ n := by gcongr
    _ = _ := by rw [← mul_pow, mul_left_comm, ← exp_add]; simp [← pow_mul, mul_comm]


#print axioms Nightfall.GLN.Fourier.Hull.near_sharp
end Nightfall.GLN.Fourier

