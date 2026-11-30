import Theorem2

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV21 (canonicalCoeffs F2 binaryChar pair secretSigns
  frequencyEval actual_threshold_simulation)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber)
set_option maxHeartbeats 20000000
noncomputable section
variable {I P : Type*} [Fintype I] [LinearOrder I] [Fintype P] [DecidableEq P]

/-- Remark 8: a separate localization cover and fiber bound are required.
No tensor-specific estimate is assumed for arbitrary character families. -/
theorem general_localization_simulation (g : I → P → F2)
    (d : ℕ) (hd : 1≤d) (Act : Finset (Finset I))
    (hAct3 : ∀ U ∈ Act,3≤U.card)
    (hvan : ∀ U,U∉Act → ∀ x,ellC g U x=0)
    (Aconst : ℕ → ℝ) (hA0 : ∀ u,0≤Aconst u)
    (hAct : ∀ u,3≤u → u≤d → ∀ S⊆Act.filter (fun U => U.card=u),
      ∀ (g' : (I → Bool) → ℝ) (M : ℝ),IsPoly g' d → 0≤M →
        (∀ y,|g' y|≤M) → ∀ y,|clusterLin S (ellC g) g' y|≤Aconst u*M)
    (Kf : ℕ) (hKf : 1≤Kf)
    (hfib : ∀ z,(primitiveFiber g d z).card≤Kf)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ J : Finset I,J.card≤ min (Fintype.card I)
      ⌊(Kf:ℝ)*(2*(d:ℝ)^2*3^(d-1)*Wabs d Aconst)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : P → F2 =>
          ε < |F (fun i => secretSigns g s i.val)-ambientEval (secretSigns g s) c|)).card:ℝ)≤
        δ*(Fintype.card (P → F2):ℝ) := by
  set W := Wabs d Aconst with hW
  have hW1 : 1 ≤ W := Wabs_ge_one _ _ hA0
  have hGb : ∀ x, |ambientEval x (canonicalCoeffs g c)| ≤ W := fun x => by
    have := abstract_norm_bound g d Act hAct3 hvan Aconst hA0 hAct c hc 1 zero_le_one hbd x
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
  have hfib' : ∀ v : P → F2, (A.filter (fun S => (∑ i ∈ S, g i) = v)).card ≤ Kf := by
    intro v
    have he : A.filter (fun S => (∑ i ∈ S, g i) = v) = primitiveFiber g d v := by
      ext S
      simp only [A, primitiveFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he]
    exact hfib v
  have heq : ∀ s : P → F2,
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
  set B : ℝ := (Kf:ℝ) * H^2 / (ε^2 * δ) with hB
  by_cases hfull : Fintype.card I ≤ ⌊B⌋₊
  · refine ⟨univ, ?_, fun y => ambientEval (fun i => y ⟨i, Finset.mem_univ i⟩) c, ?_⟩
    · rw [Finset.card_univ]
      exact le_min le_rfl hfull
    · have hz : ∀ s ∈ (univ : Finset (P → F2)),
          ¬ (ε < |ambientEval (fun i => secretSigns g s i) c - ambientEval (secretSigns g s) c|) := by
        intro s _
        simp only [sub_self, abs_zero, not_lt]
        exact hε.le
      calc _ = (0:ℝ) := by
            norm_cast
            apply Finset.card_eq_zero.mpr
            apply Finset.filter_eq_empty_iff.mpr
            intro s hs
            exact hz s hs
        _ ≤ _ := by positivity
  · obtain ⟨J, hJ, F, hF⟩ := actual_threshold_simulation A (canonicalCoeffs g c) g Kf H ε δ (by omega) hHpos
      hε hδ hroot' hfib'
    refine ⟨J, ?_, F, ?_⟩
    · have hJ' : J.card ≤ ⌊B⌋₊ := Nat.le_floor hJ
      exact le_min (by omega) hJ'
    · have hset : univ.filter (fun s : P → F2 =>
          ε < |F (fun i => secretSigns g s i.val) - ambientEval (secretSigns g s) c|) =
          univ.filter (fun s : P → F2 =>
            ε < |frequencyEval A (fun S => ∑ i ∈ S, g i) (canonicalCoeffs g c) s -
              F (fun i => secretSigns g s i.val)|) := by
        apply Finset.filter_congr
        intro s _
        rw [heq s, abs_sub_comm]
      rw [hset]
      linarith [hF]


end
end Nightfall.TC21
#print axioms Nightfall.TC21.general_localization_simulation
