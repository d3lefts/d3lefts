import Model
import Truncation
import Mathlib.Data.Fintype.Powerset

namespace Nightfall.TensorCharacterV21
open Finset
open Nightfall.TensorCharacterV12 (rootInfluence fiber threshold_fiber_budget)
set_option maxHeartbeats 20000000

noncomputable def frequencyEval {A P : Type*} [Fintype P]
    (S : Finset A) (z : A → P → Binary) (g : A → ℝ) (s : P → Binary) : ℝ :=
  ∑ a ∈ S, g a * binaryChar (pair s (z a))

private theorem grouped_frequency_eval {A P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset A) (z : A → P → Binary) (g : A → ℝ) (s : P → Binary) :
    (∑ v : P → Binary, fiber S z g v * binaryChar (pair s v)) =
      frequencyEval S z g s := by
  classical
  unfold frequencyEval Nightfall.TensorCharacterV12.fiber
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise S z (fun a => g a * binaryChar (pair s (z a)))]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

theorem actual_frequency_parseval {A P : Type*} [Fintype P] [DecidableEq P]
    (S : Finset A) (z : A → P → Binary) (g : A → ℝ) :
    (∑ s : P → Binary, (frequencyEval S z g s)^2) =
      (Fintype.card (P → Binary) : ℝ) * ∑ v : P → Binary, (fiber S z g v)^2 := by
  classical
  let b := fiber S z g
  let C := (Fintype.card (P → Binary) : ℝ)
  calc
    _ = ∑ s : P → Binary, (∑ v : P → Binary, b v * binaryChar (pair s v))^2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show (∑ v : P → Binary, b v * binaryChar (pair s v)) =
        frequencyEval S z g s from grouped_frequency_eval S z g s]
    _ = ∑ s : P → Binary, ∑ v : P → Binary, ∑ w : P → Binary,
          (b v * b w) * (binaryChar (pair s v) * binaryChar (pair s w)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = ∑ v : P → Binary, ∑ w : P → Binary, (b v * b w) *
          ∑ s : P → Binary, binaryChar (pair s v) * binaryChar (pair s w) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ v : P → Binary, ∑ w : P → Binary, (b v*b w) * (if v=w then C else 0) := by
      simp_rw [actual_uniform_character_orthogonality]
      rfl
    _ = ∑ v : P → Binary, C * (b v)^2 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_eq_single v]
      · simp <;> ring
      · intro w _ hne
        simp [Ne.symm hne]
      · simp
    _ = _ := by rw [Finset.mul_sum]

noncomputable def transcriptPolynomial {I : Type*} [DecidableEq I]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (J : Finset I)
    (y : J → Bool) : ℝ :=
  ∑ S ∈ A.filter (fun S => S ⊆ J), g S *
    ∏ i ∈ S, cubeSign (if hi : i ∈ J then y ⟨i,hi⟩ else false)

private theorem transcript_eval {I P : Type*} [DecidableEq I] [Fintype P]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (J : Finset I)
    (p : I → P → Binary) (s : P → Binary) :
    transcriptPolynomial A g J (fun i => secretSigns p s i.val) =
      frequencyEval (A.filter (fun S => S ⊆ J)) (fun S => ∑ i ∈ S, p i) g s := by
  classical
  unfold transcriptPolynomial frequencyEval
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  rw [← actual_walsh_model p s S]
  apply Finset.prod_congr rfl
  intro i hi
  have hJ := (Finset.mem_filter.mp hS).2 hi
  simp [hJ]

private theorem frequency_eval_sub {I P : Type*} [DecidableEq I] [Fintype P]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (J : Finset I)
    (p : I → P → Binary) (s : P → Binary) :
    frequencyEval A (fun S => ∑ i ∈ S, p i) g s -
      frequencyEval (A.filter (fun S => S ⊆ J)) (fun S => ∑ i ∈ S, p i) g s =
      frequencyEval (A.filter (fun S => ¬ S ⊆ J)) (fun S => ∑ i ∈ S, p i) g s := by
  classical
  unfold frequencyEval
  have he := Finset.sum_filter_add_sum_filter_not A (fun S => S ⊆ J)
    (fun S => g S * binaryChar (pair s (∑ i ∈ S, p i)))
  linarith

-- Actual finite source terminal, with deterministic transcript estimator and
-- exact uniform-secret failure probability. Only the two quantitative inputs
-- (root influence and primitive fiber cap) are left to the main theorem.
theorem actual_threshold_simulation {I P : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [DecidableEq P]
    (A : Finset (Finset I)) (g : Finset I → ℝ) (p : I → P → Binary)
    (K : ℕ) (H eps delta : ℝ) (hK : 0 < K) (hH : 0 < H)
    (heps : 0 < eps) (hdelta : 0 < delta)
    (hroot : (∑ i, rootInfluence A g i) ≤ H)
    (hfiber : ∀ v : P → Binary,
      (A.filter (fun S => (∑ i ∈ S, p i) = v)).card ≤ K) :
    ∃ J : Finset I, (J.card : ℝ) ≤ (K:ℝ)*H^2/(eps^2*delta) ∧
      ∃ F : (J → Bool) → ℝ,
      ((univ.filter (fun s : P → Binary =>
        eps < |frequencyEval A (fun S => ∑ i ∈ S,p i) g s -
          F (fun i => secretSigns p s i.val)|)).card : ℝ) ≤
        (Fintype.card (P → Binary) : ℝ)*delta := by
  classical
  have hr : 0 < eps^2*delta := by positivity
  obtain ⟨J,hJ,henergy⟩ := threshold_fiber_budget A g (fun S => ∑ i ∈ S,p i)
    K H (eps^2*delta) hK hH hr hroot hfiber
  let F := transcriptPolynomial A g J
  let E : (P → Binary) → ℝ := fun s =>
    frequencyEval A (fun S => ∑ i ∈ S,p i) g s - F (fun i => secretSigns p s i.val)
  have hE (s : P → Binary) :
      E s = frequencyEval (A.filter (fun S => ¬ S ⊆ J)) (fun S => ∑ i ∈ S,p i) g s := by
    change frequencyEval A (fun S => ∑ i ∈ S,p i) g s -
      transcriptPolynomial A g J (fun i => secretSigns p s i.val) = _
    rw [transcript_eval, frequency_eval_sub]
  have hRisk : (∑ s, (E s)^2) ≤
      (Fintype.card (P → Binary) : ℝ) * (eps^2*delta) := by
    simp_rw [hE]
    rw [actual_frequency_parseval]
    exact mul_le_mul_of_nonneg_left henergy (by positivity)
  let bad := (univ : Finset (P → Binary)).filter (fun s => eps < |E s|)
  have hbad : (bad.card : ℝ)*eps^2 ≤ ∑ s ∈ bad, (E s)^2 := by
    rw [← nsmul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro s hs
    have he := le_of_lt (Finset.mem_filter.mp hs).2
    rw [← sq_abs (E s)]
    exact pow_le_pow_left₀ heps.le he 2
  have hsub : (∑ s ∈ bad, (E s)^2) ≤ ∑ s, (E s)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  refine ⟨J,hJ,F,?_⟩
  change (bad.card : ℝ) ≤ _
  apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos heps))
  calc
    _ ≤ (Fintype.card (P → Binary) : ℝ)*(eps^2*delta) := hbad.trans (hsub.trans hRisk)
    _ = _ := by ring

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.actual_frequency_parseval
#print axioms Nightfall.TensorCharacterV21.actual_threshold_simulation
