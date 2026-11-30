import ExponentRisk
import LossTransfer

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Selector (monomial flip monomial_flip)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (canonicalCoeffs F2 binaryChar pair secretSigns
  frequencyEval actual_threshold_risk transcriptPolynomial risk_transcript_eval)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber Kbound)
set_option maxHeartbeats 20000000
noncomputable section

section Cube
variable {I : Type*} [Fintype I] [LinearOrder I]

def keep (J : Finset I) (c : Coeff I) : Coeff I :=
  fun S => if S ⊆ J then c S else 0

def dropOne (i : I) (c : Coeff I) : Coeff I :=
  fun S => if i ∈ S then 0 else c S

def dropCoords (D : Finset I) (c : Coeff I) : Coeff I :=
  fun S => if ∀ i ∈ D, i ∉ S then c S else 0

theorem dropOne_eval (i : I) (c : Coeff I) (x : I → Bool) :
    ambientEval x (dropOne i c) =
      (ambientEval x c + ambientEval (flip x i) c)/2 := by
  classical
  change (∑ S : Finset I, (if i ∈ S then 0 else c S)*monomial x S) =
    ((∑ S : Finset I, c S*monomial x S) +
      (∑ S : Finset I, c S*monomial (flip x i) S))/2
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [monomial_flip]
  by_cases h : i ∈ S <;> simp [h] <;> ring

theorem dropOne_bound (i : I) (c : Coeff I) (M : ℝ) (hc : Bounded c M) :
    Bounded (dropOne i c) M := by
  intro x
  rw [dropOne_eval, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h := abs_add_le (ambientEval x c) (ambientEval (flip x i) c)
  linarith [hc x, hc (flip x i)]

theorem dropCoords_bound (D : Finset I) (c : Coeff I) (M : ℝ) (hc : Bounded c M) :
    Bounded (dropCoords D c) M := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have he : dropCoords ∅ c = c := by
      funext S
      simp [dropCoords]
    rw [he]
    exact hc
  | insert i D hi ih =>
    have he : dropCoords (insert i D) c = dropOne i (dropCoords D c) := by
      funext S
      by_cases hs : i ∈ S <;> simp [dropCoords, dropOne, hs]
    rw [he]
    exact dropOne_bound i _ M ih

theorem keep_bound (J : Finset I) (c : Coeff I) (M : ℝ) (hc : Bounded c M) :
    Bounded (keep J c) M := by
  classical
  have he : keep J c = dropCoords (univ \ J) c := by
    funext S
    have h : (∀ i ∈ (univ \ J : Finset I), i ∉ S) ↔ S ⊆ J := by
      constructor
      · intro h i hi
        by_contra hn
        exact h i (by simp [hn]) hi
      · intro h i hi hs
        exact (Finset.mem_sdiff.mp hi).2 (h hs)
    unfold keep dropCoords
    by_cases hs : S ⊆ J
    · rw [if_pos hs, if_pos (h.mpr hs)]
    · rw [if_neg hs, if_neg (fun hh => hs (h.mp hh))]
  rw [he]
  exact dropCoords_bound _ _ _ hc

theorem keep_degree (J : Finset I) (c : Coeff I) (d : ℕ) (hc : Degree c d) :
    Degree (keep J c) d := by
  intro S hS
  simp [keep, hc S hS]

theorem keep_eval_depends (J : Finset I) (c : Coeff I) (x y : I → Bool)
    (h : ∀ i ∈ J, x i = y i) : ambientEval x (keep J c) = ambientEval y (keep J c) := by
  rw [ambientEval_def, ambientEval_def]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S ⊆ J
  · simp only [keep, if_pos hs]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i (hs hi)]
  · simp [keep, hs]

theorem ambient_hasDegree (c : Coeff I) (d : ℕ) (hc : Degree c d) :
    Nightfall.TensorCharacterV21.HasDegree (fun x => ambientEval x c) d := by
  refine ⟨c,hc,fun x => ?_⟩
  rfl

end Cube

section Main
variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]

/-- Actual squared-risk source theorem; the estimator is a bounded polynomial on
the entire original cube, and its value depends only on the selected rows.
The full-read fallback outputs the original polynomial. -/
theorem tensor_risk_of_fiber (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber (prefixTensor f L) d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * Wt d (Qn K) L)^2 / r⌋₊ ∧
      ∃ a : Coeff I, Degree a d ∧ Bounded a (Wt d (Qn K) L) ∧
        (∀ x y : I → Bool, (∀ i ∈ J, x i = y i) → ambientEval x a = ambientEval y a) ∧
        (∑ s : Coord K L → F2,
          (ambientEval (secretSigns (prefixTensor f L) s) c -
           ambientEval (secretSigns (prefixTensor f L) s) a)^2) ≤
          (Fintype.card (Coord K L → F2) : ℝ)*r := by
  classical
  set g := prefixTensor f L with hg
  set W := Wt d (Qn K) L with hW
  have hW1 : 1 ≤ W := Wabs_ge_one _ _ (Aop_nonneg d (Qn K) L)
  have hGb : ∀ x, |ambientEval x (canonicalCoeffs g c)| ≤ W := fun x => by
    have := tensor_norm_bound f L hb hinj hK d c hc 1 zero_le_one hbd x
    simpa using this
  set H := 2 * (d:ℝ)^2 * 3^(d-1) * W with hH
  have hHpos : 0 < H := by positivity
  have hGdeg : ∀ S, d < S.card → (canonicalCoeffs g c) S = 0 :=
    fun S hS => Nightfall.TensorCharacterV21.canonical_coeffs_degree g c d hc S hS
  have hroot : (∑ i, Nightfall.TensorCharacterV21.walshRoot (canonicalCoeffs g c) i) ≤ H := by
    have := Nightfall.TensorCharacterV21.root_influence_sum (canonicalCoeffs g c) d W hd (by linarith) hGdeg
      (fun x => by rw [subpoly_eq]; exact hGb _)
    exact this
  let A : Finset (Finset I) :=
    univ.filter (fun S => Nightfall.TensorCharacterV12.Wave6.Primitive g S ∧ S.card ≤ d)
  have hroot' : (∑ i, Nightfall.TensorCharacterV12.rootInfluence A (canonicalCoeffs g c) i) ≤ H :=
    (Finset.sum_le_sum fun i _ => rootInf_le A (canonicalCoeffs g c) i).trans hroot
  have hfib' : ∀ v : Coord K L → F2, (A.filter (fun S => (∑ i ∈ S, g i) = v)).card ≤ Kf := by
    intro v
    have he : A.filter (fun S => (∑ i ∈ S, g i) = v) = primitiveFiber g d v := by
      ext S
      simp only [A, primitiveFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he]
    exact hfib v
  have heq : ∀ s : Coord K L → F2,
      frequencyEval A (fun S => ∑ i ∈ S, g i) (canonicalCoeffs g c) s = ambientEval (secretSigns g s) c := by
    intro s
    have hcc := Nightfall.TensorCharacterV21.canonical_coeffs_code g c
      (fun v => binaryChar (pair s v))
    simp only [Nightfall.TensorCharacterV21.freq] at hcc
    rw [ambient_code, ← hcc]
    unfold frequencyEval
    apply Finset.sum_subset (Finset.subset_univ A)
    intro S _ hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hS
    rcases hS with hS | hS
    · rw [Nightfall.TensorCharacterV21.canonical_coeffs_primitive g c S hS, zero_mul]
    · rw [hGdeg S hS, zero_mul]
  set B : ℝ := (Kf:ℝ)*H^2/r with hB
  by_cases hfull : Fintype.card I ≤ ⌊B⌋₊
  · refine ⟨univ, ?_, c, hc, ?_, ?_, ?_⟩
    · rw [Finset.card_univ]
      exact le_min le_rfl hfull
    · intro x
      exact (hbd x).trans hW1
    · intro x y h
      have he : x = y := funext (fun i => h i (mem_univ i))
      rw [he]
    · simp
      positivity
  · obtain ⟨J,hJ,hR⟩ := actual_threshold_risk A (canonicalCoeffs g c) g Kf H r
      (by omega) hHpos hr hroot' hfib'
    have hJ' : J.card ≤ ⌊B⌋₊ := Nat.le_floor hJ
    let a := keep J (canonicalCoeffs g c)
    have htrans (s : Coord K L → F2) :
        transcriptPolynomial A (canonicalCoeffs g c) J
          (fun i => secretSigns g s i.val) = ambientEval (secretSigns g s) a := by
      rw [risk_transcript_eval, ambientEval_def]
      unfold frequencyEval
      calc
        _ = ∑ S ∈ A.filter (fun S => S ⊆ J), (a S)*monomial (secretSigns g s) S := by
          apply Finset.sum_congr rfl
          intro S hS
          have hs := (Finset.mem_filter.mp hS).2
          rw [show a S = canonicalCoeffs g c S by simp [a,keep,hs]]
          congr 1
          exact (Nightfall.TensorCharacterV21.actual_walsh_model g s S).symm
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro S _ hs
          have hn : ¬(S ∈ A ∧ S ⊆ J) := by simpa only [Finset.mem_filter] using hs
          by_cases hj : S ⊆ J
          · have ha : S ∉ A := fun ha => hn ⟨ha,hj⟩
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at ha
            rcases ha with hp | hd'
            · simp [a,keep,Nightfall.TensorCharacterV21.canonical_coeffs_primitive g c S hp]
            · simp [a,keep,hGdeg S hd']
          · simp [a,keep,hj]
    refine ⟨J,le_min (by omega) hJ',a,keep_degree J _ d hGdeg,
      keep_bound J _ W hGb,fun x y h => keep_eval_depends J _ x y h,?_⟩
    simp_rw [heq, htrans] at hR
    exact hR

end Main
end
end Nightfall.TC21

#print axioms Nightfall.TC21.keep_bound
#print axioms Nightfall.TC21.tensor_risk_of_fiber
