import AffineCapture
import CauchyTrace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

open scoped BigOperators NumberField
open NumberField Module Real Height
namespace Nightfall.Flagship

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

/-- Exact integral Cauchy bound, computed from the monic relation. -/
def cauchyB {d : ℕ} (c : Fin d → ℤ) : ℕ :=
  1 + ∑ i, (c i).natAbs

theorem cauchyB_pos {d : ℕ} (c : Fin d → ℤ) : 0 < cauchyB c := by
  unfold cauchyB
  omega

theorem cauchyB_dominates {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) :
    (∑ i : Fin d, |(c i : ℝ)| * (cauchyB c : ℝ)^i.val) ≤
      (cauchyB c : ℝ)^d := by
  have hB : (1 : ℝ) ≤ cauchyB c := by
    exact_mod_cast (cauchyB_pos c)
  calc
    _ ≤ ∑ i : Fin d, |(c i : ℝ)| * (cauchyB c : ℝ)^(d-1) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (abs_nonneg _)
    _ = (∑ i : Fin d, |(c i : ℝ)|) * (cauchyB c : ℝ)^(d-1) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ (cauchyB c : ℝ) * (cauchyB c : ℝ)^(d-1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold cauchyB
      push_cast
      have h : (∑ i : Fin d, |(c i : ℝ)|) = ∑ i, ((c i).natAbs : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      rw [h]
      linarith
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hd]

/-- No height oracle is needed for an integral generator: the archimedean
    Cauchy bound controls its absolute logarithmic height. -/
theorem integral_embedding_height_le (z : K) (hz : IsIntegral ℤ z)
    (B : ℕ) (hB : ∀ σ : K →+* ℂ, ‖σ z‖ ≤ B) :
    absLogHeight₁ z ≤ B := by
  classical
  rw [absLogHeight₁_eq_placeAverage,
    placeAverage_eq_embeddings_add_primeAverage (b := fun _ => 0)]
  · have hs : (∑ σ : K →+* ℂ,
        log⁺ ((Place.infinite (InfinitePlace.mk σ)).abs z)) ≤
          ∑ _ : K →+* ℂ, (B : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [Place.abs_infinite, InfinitePlace.apply]
      rw [posLog_apply]
      exact max_le (Nat.cast_nonneg B)
        ((Real.log_le_self (norm_nonneg (σ z))).trans (hB σ))
    have hsum : (∑ _ : K →+* ℂ, (B : ℝ)) =
        (finrank ℚ K : ℝ) * B := by
      simp [Embeddings.card]
    rw [hsum] at hs
    have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
    simp only [primeAverage, zero_mul, finsum_zero, zero_div, add_zero]
    exact (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hs)
  · intro v
    have hv := Place.abs_finite_le_one_of_isIntegral v hz
    rw [posLog_apply, max_eq_left (Real.log_nonpos ((Place.finite v).abs.nonneg z) hv), zero_mul]

theorem powerBasis_generator_height_le (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen^i.val = 0) :
    absLogHeight₁ pb.gen ≤ cauchyB c := by
  apply integral_embedding_height_le
  · exact Nightfall.FiniteClassification.generator_integral_from_monic_relation c pb.gen hc
  · intro σ
    refine Nightfall.FiniteClassification.monic_relation_norm_le pb.dim_pos c (σ pb.gen) ?_
      (cauchyB c : ℝ) (by exact_mod_cast cauchyB_pos c) (cauchyB_dominates pb.dim_pos c)
    have h := congrArg σ hc
    simpa only [map_add,map_sum,map_mul,map_pow,map_zero,map_intCast] using h

/-- Integer majorants add with a safe integer overhead for each addition. -/
theorem height_sum_majorant {L : Type} (s : Finset L) (z : L → K) (H : L → ℕ)
    (h : ∀ i ∈ s, absLogHeight₁ (z i) ≤ H i) :
    absLogHeight₁ (∑ i ∈ s, z i) ≤ (∑ i ∈ s, (H i + 2) : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hi := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hz := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add]
    have hlog : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
    have hsum := NumberField.absLogHeight₁_add_le (z a) (∑ i ∈ s, z i)
    push_cast at hi ⊢
    linarith

/-- Pure integer coefficient height bound for a rational power-basis row. -/
def coordinateHeight {d : ℕ} (B : ℕ) (r : Fin d → ℚ) : ℕ :=
  ∑ i, (max (r i).num.natAbs (r i).den + i.val * B + 2)

theorem coordinateHeight_sound {d : ℕ} (B : ℕ) (θ : K)
    (hθ : absLogHeight₁ θ ≤ B) (r : Fin d → ℚ) :
    absLogHeight₁ (∑ i : Fin d, (r i : K) * θ^i.val) ≤ coordinateHeight B r := by
  unfold coordinateHeight
  apply height_sum_majorant
  intro i _
  have hm := NumberField.absLogHeight₁_mul_le (r i : K) (θ^i.val)
  rw [NumberField.absLogHeight₁_ratCast, NumberField.absLogHeight₁_pow] at hm
  have hr : Real.log (max (r i).num.natAbs (r i).den : ℕ) ≤
      (max (r i).num.natAbs (r i).den : ℕ) := Real.log_le_self (by positivity)
  have hi : (i.val : ℝ) * absLogHeight₁ θ ≤ (i.val : ℝ) * B :=
    mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg _)
  push_cast at hr ⊢
  linarith

section Bound

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D] [DecidableEq I]

/-- Choose an explicit growth level from the field degree and term count. -/
def thresholdLevel (degree terms : ℕ) : ℕ := max degree terms

def thresholdA (terms discBound : ℕ) (H : J → I → ℕ) (t : ℕ) : ℕ :=
  1 + discBound + GrowthScale.slowest (t+5)^terms *
    (1 + terms + ∑ j, ∑ i, H j i)

def effectiveThreshold (degree terms discBound : ℕ) (H : J → I → ℕ) : ℕ :=
  let t := thresholdLevel degree terms
  2 ^ GrowthScale.slowest (t+14) * thresholdA terms discBound H t

theorem effectiveThreshold_pos (degree terms discBound : ℕ) (H : J → I → ℕ) :
    0 < effectiveThreshold degree terms discBound H := by
  unfold effectiveThreshold thresholdA
  dsimp only
  positivity

/-- A single explicit natural bound controls all active supports,
    all equations and all possible block counts. -/
theorem effectiveThreshold_height_bounds (a : J → I → K) (H : J → I → ℕ)
    (hH : ∀ j i, absLogHeight₁ (a j i) ≤ H j i) (discBound : ℕ) (t : ℕ) :
    ∀ (S : Finset I), ∀ k ≤ S.card, ∀ j : J,
      GrowthScale.slowest (t+5) ^ k *
        (1 + (log S.card + absLogHeight (fun i : S => a j i))) ≤
        (thresholdA (Fintype.card I) discBound H t : ℝ) := by
  classical
  intro S k hk j
  have hs : S.card ≤ Fintype.card I := Finset.card_le_univ S
  have hheight : absLogHeight (fun i : S => a j i) ≤
      (∑ j' : J, ∑ i : I, H j' i : ℕ) := by
    calc
      _ ≤ affineAbsLogHeight (fun i : S => a j i) :=
        NumberField.absLogHeight_le_affineAbsLogHeight _
      _ ≤ ∑ i : S, absLogHeight₁ (a j i) := NumberField.affineAbsLogHeight_le_sum _
      _ ≤ ∑ i : S, (H j i : ℝ) := Finset.sum_le_sum (fun i _ => hH j i)
      _ ≤ ∑ i : I, (H j i : ℝ) := by
        calc
          _ = ∑ i ∈ S, (H j i : ℝ) := Finset.sum_coe_sort S (fun i : I => (H j i : ℝ))
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun i _ _ => Nat.cast_nonneg (H j i))
      _ ≤ ∑ j' : J, ∑ i : I, (H j' i : ℝ) :=
        Finset.single_le_sum (fun j' _ => Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _))
          (Finset.mem_univ j)
      _ = _ := by simp only [Nat.cast_sum]
  have hlog : Real.log S.card ≤ (Fintype.card I : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hs)
  have hpow : (GrowthScale.slowest (t+5) : ℝ)^k ≤
      (GrowthScale.slowest (t+5) : ℝ)^Fintype.card I :=
    pow_le_pow_right₀ (GrowthScale.slowest.one_le_cast _) (hk.trans hs)
  have hnon : 0 ≤ 1 + (log S.card + absLogHeight (fun i : S => a j i)) := by
    have hL : 0 ≤ Real.log S.card := by
      by_cases hz : S.card = 0
      · simp [hz]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    linarith [NumberField.absLogHeight_nonneg (fun i : S => a j i)]
  calc
    _ ≤ (GrowthScale.slowest (t+5) : ℝ)^Fintype.card I *
      (1 + ((Fintype.card I : ℝ) + (∑ j' : J, ∑ i : I, H j' i : ℕ))) := by
        exact mul_le_mul hpow (by linarith) hnon (by positivity)
    _ ≤ _ := by
      unfold thresholdA
      push_cast
      simp only [add_assoc]
      linarith [show (0 : ℝ) ≤ (discBound : ℝ) from Nat.cast_nonneg discBound]

/-- Actual affine-system capture with a computed natural threshold. Its
    numerical coefficient majorants are certified by coordinateHeight_sound,
    not by bounds depending on the input point. -/
theorem computed_affine_capture (a : J → I → K) (α : I → D → ℕ)
    (H : J → I → ℕ) (hH : ∀ j i, absLogHeight₁ (a j i) ≤ H j i)
    (discBound : ℕ) (hdisc : log |(discr K : ℝ)| ≤ discBound)
    (x : D → K) (n : ℕ)
    (hn : effectiveThreshold (finrank ℚ K) (Fintype.card I) discBound H ≤ n) :
    (∀ j, ∑ i : I, a j i * affineMonomial α (fun d => x d ^ n) i = 0) ↔
      affineBinomialLocus (rootTable K) a (affineMonomial α (fun d => x d ^ n)) := by
  let t := thresholdLevel (finrank ℚ K) (Fintype.card I)
  let A := thresholdA (Fintype.card I) discBound H t
  have hcard : Fintype.card I ≤ GrowthScale.slowest.dim t :=
    GrowthScale.slowest.le_dim_of_le_add_two (by unfold t thresholdLevel; omega)
  have hdegree : finrank ℚ K ≤ GrowthScale.slowest t :=
    (GrowthScale.slowest.le_dim_of_le_add_two (by unfold t thresholdLevel; omega)).trans
      (GrowthScale.slowest.dim_le_size t)
  have ha : discBound ≤ A := by
    unfold A thresholdA
    omega
  have hlargeNat : 2 ^ GrowthScale.slowest (t+14) * A ≤ n := hn
  have hlarge : (2 : ℝ)^GrowthScale.slowest (t+14) * (A : ℝ) ≤ n := by
    exact_mod_cast hlargeNat
  have hn_pos := (effectiveThreshold_pos (finrank ℚ K) (Fintype.card I) discBound H).trans_le hn
  exact uniform_affine_polynomial_capture a α GrowthScale.slowest t A hdegree
    (hdisc.trans (by exact_mod_cast ha)) hcard
    (effectiveThreshold_height_bounds a H hH discBound t) x n hn_pos hlarge

end Bound
#print axioms cauchyB_dominates
#print axioms powerBasis_generator_height_le
#print axioms coordinateHeight_sound
#print axioms computed_affine_capture
end Nightfall.Flagship
