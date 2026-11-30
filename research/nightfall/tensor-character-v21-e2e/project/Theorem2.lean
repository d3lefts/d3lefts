import Theorem1
import SimulationCore
import RootInfluence
import ActualFiber

/-!
# Theorem 2 (Nonadaptive approximation), manuscript v2.1

A deterministic nonadaptive estimator reading only original coordinates
`x_a(s)`, `a ∈ J`, with `|J| ≤ min(|R|, ⌊K (2d²3^{d-1}W_d)² / (ε²δ)⌋)`,
fails (`|F - P(x(s))| > ε`) on at most a `δ` fraction of secrets.
Here the fiber constant `K` is any bound on primitive frequency fibers:
`K_d` of (1) by Lemma 9, and `K̃_d` when the small-degree refinement is used.
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Selector (monomial)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (canonicalCoeffs F2 binaryChar pair secretSigns
  frequencyEval actual_threshold_simulation)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber Kbound)
set_option maxHeartbeats 20000000
noncomputable section

/-- Decidable equality on tensor coordinates (classical; used only to form the
finite type of secrets `Coord K L → F₂`). -/
noncomputable instance coordDecidableEq {K : Type*} (n : ℕ) : DecidableEq (Coord K n) :=
  Classical.decEq _

section Bridges
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem subpoly_eq (c : Coeff I) (x : I → Bool) :
    Nightfall.TensorCharacterV21.subpoly univ c x = ambientEval (fun i => !x i) c := by
  unfold Nightfall.TensorCharacterV21.subpoly
  rw [Finset.powerset_univ]
  show _ = ∑ S : Finset I, c S * ∏ i ∈ S, sign (!x i)
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  unfold AaronsonAmbainis.chi
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [sign]

theorem rootInf_le (A : Finset (Finset I)) (c : Coeff I) (a : I) :
    Nightfall.TensorCharacterV12.rootInfluence A c a ≤
      Nightfall.TensorCharacterV21.walshRoot c a := by
  unfold Nightfall.TensorCharacterV12.rootInfluence Nightfall.TensorCharacterV12.influence
    Nightfall.TensorCharacterV21.walshRoot
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact hS.2
  · intro _ _ _
    positivity

end Bridges

section Main
variable {I K : Type*} [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K]

/-- Theorem 2 for an arbitrary primitive-fiber bound `Kf`. -/
theorem simulation_of_fiber (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber (prefixTensor f L) d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * Wt d (Qn K) L)^2 / (ε^2 * δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
            ambientEval (secretSigns (prefixTensor f L) s) c|)).card : ℝ) ≤
          δ * (Fintype.card (Coord K L → F2) : ℝ) := by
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
  set B : ℝ := (Kf:ℝ) * H^2 / (ε^2 * δ) with hB
  by_cases hfull : Fintype.card I ≤ ⌊B⌋₊
  · refine ⟨univ, ?_, fun y => ambientEval (fun i => y ⟨i, Finset.mem_univ i⟩) c, ?_⟩
    · rw [Finset.card_univ]
      exact le_min le_rfl hfull
    · have hz : ∀ s ∈ (univ : Finset (Coord K L → F2)),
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
    · have hset : univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns g s i.val) - ambientEval (secretSigns g s) c|) =
          univ.filter (fun s : Coord K L → F2 =>
            ε < |frequencyEval A (fun S => ∑ i ∈ S, g i) (canonicalCoeffs g c) s -
              F (fun i => secretSigns g s i.val)|) := by
        apply Finset.filter_congr
        intro s _
        rw [heq s, abs_sub_comm]
      rw [hset]
      linarith [hF]

/-- Theorem 2 with the general multiplicity bound `K_d` of (1) (Lemma 9). -/
theorem nonadaptive_simulation_general (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d)
    (c : Coeff I) (hc : Degree c d) (hbd : Bounded c 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kbound L (Qn K) d : ℝ) * (2 * (d:ℝ)^2 * 3^(d-1) * Wt d (Qn K) L)^2 / (ε^2 * δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ,
        ((univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
            ambientEval (secretSigns (prefixTensor f L) s) c|)).card : ℝ) ≤
          δ * (Fintype.card (Coord K L → F2) : ℝ) :=
  simulation_of_fiber f L hb hinj hK d hd (Kbound L (Qn K) d) (le_max_left _ _)
    (fun z => Nightfall.TensorCharacterV21.primitive_fiber_bound f L hb hinj d z)
    c hc hbd ε δ hε hδ

/-- Degree zero requires no queries. -/
theorem degree_zero_simulation (c : Coeff I) (hc : Degree c 0) (P : Type*) [Fintype P]
    (g : I → P → F2) :
    ∃ F : ℝ, ∀ s : P → F2, ambientEval (secretSigns g s) c = F := by
  refine ⟨c ∅, fun s => ?_⟩
  rw [ambientEval_def, Finset.sum_eq_single ∅]
  · simp [monomial]
  · intro S _ hS
    rw [hc S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), zero_mul]
  · simp

end Main
end
end Nightfall.TC21
