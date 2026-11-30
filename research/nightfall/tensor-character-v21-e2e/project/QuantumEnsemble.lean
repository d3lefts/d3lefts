import ExponentRisk
import QuantumDegree
import LossTransfer

/-! Corollary 3: finite mixed-state ensembles, and the deterministic
nonadaptive simulator for positive query count, using the shared model.
This is source, not a certified receipt. -/

namespace Nightfall.TC21
open Finset
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (F2 secretSigns querySign)
open Nightfall.TensorCharacterV12.FiberCount (Kbound)
set_option maxHeartbeats 20000000
noncomputable section

section Ensemble
variable {I A : Type*} [Fintype I] [LinearOrder I] [Fintype A]

/-- Convex combination of bounded degree-d coefficient vectors. -/
theorem convex_coefficients (w : A → ℝ) (p : A → Coeff I) (d : ℕ)
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1)
    (hd : ∀ j, Degree (p j) d)
    (hb : ∀ j x, 0 ≤ ambientEval x (p j) ∧ ambientEval x (p j) ≤ 1) :
    ∃ g : Coeff I, Degree g d ∧
      (∀ x, ambientEval x g = ∑ j, w j * ambientEval x (p j)) ∧
      (∀ x, 0 ≤ ambientEval x g ∧ ambientEval x g ≤ 1) := by
  classical
  let g : Coeff I := fun S => ∑ j, w j * p j S
  have he (x : I → Bool) : ambientEval x g = ∑ j, w j * ambientEval x (p j) := by
    simp only [ambientEval_def, g, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  refine ⟨g, ?_, he, ?_⟩
  · intro S hS
    simp [g, fun j => hd j S hS]
  · intro x
    rw [he]
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hb j x).1)
    · calc
        _ ≤ ∑ j, w j * 1 := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (hb j x).2 (hw j))
        _ = 1 := by simpa using hm

/-- Finite mixed states represented by convex ensembles of pure states. -/
theorem quantum_ensemble_degree {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : A → E) (w : A → ℝ) (effect : E →ₗ[ℂ] E) (T : ℕ)
    (hP : ∀ x a b, a ≠ b → inner ℂ (P a x) (P b x) = 0)
    (hsum : ∀ x, ∑ a, P a x = x)
    (hU : ∀ k x, ‖U k x‖ ≤ ‖x‖)
    (hψ : ∀ j, ‖ψ j‖ ≤ 1) (hE : ∀ x, ‖effect x‖ ≤ ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (effect x)).re)
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1) :
    ∃ g : Coeff I, Degree g (T+T) ∧
      (∀ x : I → Bool, ambientEval x g = ∑ j, w j *
        (inner ℂ (run P U (ψ j) T (fun _ => querySign x))
          (effect (run P U (ψ j) T (fun _ => querySign x)))).re) ∧
      (∀ x : I → Bool, 0 ≤ ambientEval x g ∧ ambientEval x g ≤ 1) := by
  classical
  have hex j := Nightfall.TensorCharacterV21.quantum_acceptance_degree
    P U (ψ j) effect T hP hsum hU (hψ j) hE hpos
  let p : A → Coeff I := fun j => Classical.choose (hex j)
  have hp j := Classical.choose_spec (hex j)
  obtain ⟨g,hgd,hge,hgb⟩ := convex_coefficients w p (T+T) hw hm
    (fun j => (hp j).1) (fun j => (hp j).2.2)
  refine ⟨g,hgd,?_,hgb⟩
  intro x
  rw [hge]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ambientEval x (p j) = _ from (hp j).2.1 x]

end Ensemble

/-- Any scalar acceptance polynomial in [0,1] admits the exact generic
Theorem 2 budget with a clipped estimator. This connects the quantum degree
result to the original-coordinate simulator without a new oracle model. -/
theorem acceptance_simulation_clipped {I K : Type*} [Fintype I] [LinearOrder I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x, 0 ≤ ambientEval x c ∧ ambientEval x c ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kbound L (Qn K) d : ℝ) *
          (2 * (d:ℝ)^2 * 3^(d-1) * Wt d (Qn K) L)^2 / (ε^2 * δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ, (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧
        ((univ.filter (fun s : Coord K L → F2 =>
          ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
            ambientEval (secretSigns (prefixTensor f L) s) c|)).card : ℝ) ≤
          δ * (Fintype.card (Coord K L → F2) : ℝ) := by
  classical
  have hB : Bounded c 1 := fun x => by
    rw [abs_of_nonneg (hbd x).1]
    exact (hbd x).2
  obtain ⟨J,hJ,F,hF⟩ := nonadaptive_simulation_general f L hb hinj hK d hd
    c hc hB ε δ hε hδ
  let clip := Nightfall.TensorCharacterV21.clip
  refine ⟨J,hJ,fun y => clip (F y),
    fun y => Nightfall.TensorCharacterV21.clip_range (F y),?_⟩
  apply le_trans _ hF
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hs0,hs1⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨hs0,?_⟩
  let a := ambientEval (secretSigns (prefixTensor f L) s) c
  let b := F (fun i => secretSigns (prefixTensor f L) s i.val)
  have hsq := Nightfall.TensorCharacterV21.clip_loss_le a b (hbd _)
  rw [← sq_abs (a - clip b), ← sq_abs (a - b), abs_sub_comm a (clip b),
    abs_sub_comm a b] at hsq
  have hab : |clip b-a| ≤ |b-a| := by
    by_contra! hn
    have hpos : 0 < |clip b-a|+|b-a| := by
      linarith [abs_nonneg (b-a)]
    nlinarith [mul_pos (sub_pos.mpr hn) hpos]
  exact lt_of_lt_of_le hs1 hab

end
end Nightfall.TC21

#print axioms Nightfall.TC21.convex_coefficients
#print axioms Nightfall.TC21.quantum_ensemble_degree
#print axioms Nightfall.TC21.acceptance_simulation_clipped
