import TensorRisk
import NullityProjection

/-! The unchanged v2.1 risk terminal, generalized from canonical tensor
coefficients to any source-preserving primitive projection. This is a
composition lemma, not a claim that the new projection hypotheses have
already been proved. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign codeEval)
open Nightfall.TensorCharacterV12.Selector (monomial)
open Nightfall.TensorCharacterV21 (F2 binaryChar pair secretSigns
  frequencyEval actual_threshold_risk transcriptPolynomial risk_transcript_eval)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber)
set_option maxHeartbeats 20000000
noncomputable section
variable {I P : Type*} [Fintype I] [LinearOrder I] [Fintype P] [DecidableEq P]

theorem general_risk_of_projection
    (g : I → P → F2) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber g d z).card ≤ Kf)
    (W : ℝ) (hW1 : 1 ≤ W)
    (G : Coeff I →ₗ[ℝ] Coeff I)
    (hGdeg' : ∀ p, Degree p d → Degree (G p) d)
    (hGprim : ∀ p, Degree p d → Nightfall.TensorCharacterV12.Wave6.PrimitiveCoeffs g (G p))
    (hGcode : ∀ p chi, codeEval g chi (G p) = codeEval g chi p)
    (hGbd : ∀ p, Degree p d → Bounded p 1 → Bounded (G p) W)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * W)^2 / r⌋₊ ∧
      ∃ a : Coeff I, Degree a d ∧ Bounded a (W) ∧
        (∀ x y : I → Bool, (∀ i ∈ J, x i = y i) → ambientEval x a = ambientEval y a) ∧
        (∑ s : P → F2,
          (ambientEval (secretSigns (g) s) c -
           ambientEval (secretSigns (g) s) a)^2) ≤
          (Fintype.card (P → F2) : ℝ)*r := by
  classical
  have hGb : ∀ x, |ambientEval x (G c)| ≤ W := hGbd c hc hbd
  set H := 2 * (d:ℝ)^2 * 3^(d-1) * W with hH
  have hHpos : 0 < H := by positivity
  have hGdeg : ∀ S, d < S.card → (G c) S = 0 :=
    hGdeg' c hc
  have hroot : (∑ i, Nightfall.TensorCharacterV21.walshRoot (G c) i) ≤ H := by
    have := Nightfall.TensorCharacterV21.root_influence_sum (G c) d W hd (by linarith) hGdeg
      (fun x => by rw [subpoly_eq]; exact hGb _)
    exact this
  let A : Finset (Finset I) :=
    univ.filter (fun S => Nightfall.TensorCharacterV12.Wave6.Primitive g S ∧ S.card ≤ d)
  have hroot' : (∑ i, Nightfall.TensorCharacterV12.rootInfluence A (G c) i) ≤ H :=
    (Finset.sum_le_sum fun i _ => rootInf_le A (G c) i).trans hroot
  have hfib' : ∀ v : P → F2, (A.filter (fun S => (∑ i ∈ S, g i) = v)).card ≤ Kf := by
    intro v
    have he : A.filter (fun S => (∑ i ∈ S, g i) = v) = primitiveFiber g d v := by
      ext S
      simp only [A, primitiveFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he]
    exact hfib v
  have heq : ∀ s : P → F2,
      frequencyEval A (fun S => ∑ i ∈ S, g i) (G c) s = ambientEval (secretSigns g s) c := by
    intro s
    have hcc := hGcode c (fun v => binaryChar (pair s v))
    rw [ambient_code]
    change _ = codeEval g (fun v => binaryChar (pair s v)) c
    rw [← hcc]
    change (∑ S ∈ A, G c S * binaryChar (pair s (∑ i ∈ S, g i))) =
      ∑ S : Finset I, G c S * binaryChar (pair s (∑ i ∈ S, g i))
    apply Finset.sum_subset (Finset.subset_univ A)
    intro S _ hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hS
    rcases hS with hS | hS
    · rw [hGprim c hc S hS, zero_mul]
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
  · obtain ⟨J,hJ,hR⟩ := actual_threshold_risk A (G c) g Kf H r
      (by omega) hHpos hr hroot' hfib'
    have hJ' : J.card ≤ ⌊B⌋₊ := Nat.le_floor hJ
    let a := keep J (G c)
    have htrans (s : P → F2) :
        transcriptPolynomial A (G c) J
          (fun i => secretSigns g s i.val) = ambientEval (secretSigns g s) a := by
      rw [risk_transcript_eval, ambientEval_def]
      unfold frequencyEval
      calc
        _ = ∑ S ∈ A.filter (fun S => S ⊆ J), (a S)*monomial (secretSigns g s) S := by
          apply Finset.sum_congr rfl
          intro S hS
          have hs := (Finset.mem_filter.mp hS).2
          rw [show a S = G c S by simp [a,keep,hs]]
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
            · simp [a,keep,hGprim c hc S hp]
            · simp [a,keep,hGdeg S hd']
          · simp [a,keep,hj]
    refine ⟨J,le_min (by omega) hJ',a,keep_degree J _ d hGdeg,
      keep_bound J _ W hGb,fun x y h => keep_eval_depends J _ x y h,?_⟩
    simp_rw [heq, htrans] at hR
    exact hR


end
end Nightfall.TC31
#print axioms Nightfall.TC31.general_risk_of_projection
