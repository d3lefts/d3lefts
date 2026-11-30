import QuantumEnsemble

namespace Nightfall.TC21
open Finset
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (F2 secretSigns querySign)
open Nightfall.TensorCharacterV12.FiberCount (primitiveFiber Kbound)
set_option maxHeartbeats 20000000
noncomputable section

theorem acceptance_simulation_clipped_of_fiber {I K : Type*} [Fintype I] [LinearOrder I]
    [Fintype K] [DecidableEq K]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K) (d : ℕ) (hd : 1 ≤ d) (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber (prefixTensor f L) d z).card ≤ Kf)
    (c : Coeff I) (hc : Degree c d)
    (hbd : ∀ x, 0 ≤ ambientEval x c ∧ ambientEval x c ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf : ℝ) *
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
  obtain ⟨J,hJ,F,hF⟩ := simulation_of_fiber f L hb hinj hK d hd Kf hKf hfib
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


/-- The actual finite-ensemble acceptance functional. -/
def ensembleAccept {I A E : Type*} [Fintype I] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : A → E) (w : A → ℝ) (effect : E →ₗ[ℂ] E) (T : ℕ) (x : I → Bool) : ℝ :=
  ∑ j, w j * (inner ℂ (run P U (ψ j) T (fun _ => querySign x))
          (effect (run P U (ψ j) T (fun _ => querySign x)))).re

/-- Quantum corollary over the actual oracle rows and actual acceptance
functional. Fiber constant can be instantiated by either bound in Lemma 9. -/
theorem quantum_simulation_of_fiber {I K A E : Type*}
    [Fintype I] [LinearOrder I] [Fintype K] [DecidableEq K] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : I → ℕ → K → F2) (L : ℕ)
    (hb : ∀ i j, f i j ≠ 0) (hinj : Function.Injective (prefixTensor f L))
    (hK : 1 ≤ Fintype.card K)
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : A → E) (w : A → ℝ) (effect : E →ₗ[ℂ] E) (T : ℕ) (hT : 1 ≤ T)
    (hP : ∀ x a b, a ≠ b → inner ℂ (P a x) (P b x) = 0)
    (hsum : ∀ x, ∑ a, P a x = x)
    (hU : ∀ k x, ‖U k x‖ ≤ ‖x‖)
    (hψ : ∀ j, ‖ψ j‖ ≤ 1) (hE : ∀ x, ‖effect x‖ ≤ ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (effect x)).re)
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1)
    (Kf : ℕ) (hKf : 1 ≤ Kf)
    (hfib : ∀ z, (primitiveFiber (prefixTensor f L) (2*T) z).card ≤ Kf)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(Kf:ℝ)*(2*((2*T:ℕ):ℝ)^2*3^(2*T-1)*Wt (2*T) (Qn K) L)^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ, (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧
      ((univ.filter (fun s : Coord K L → F2 =>
        ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
          ensembleAccept P U ψ w effect T (secretSigns (prefixTensor f L) s)|)).card : ℝ) ≤
        δ*(Fintype.card (Coord K L → F2) : ℝ) := by
  classical
  obtain ⟨c,hc,heval,hbd⟩ := quantum_ensemble_degree P U ψ w effect T
    hP hsum hU hψ hE hpos hw hm
  have hd : Degree c (2*T) := by simpa [two_mul] using hc
  obtain ⟨J,hJ,F,hF,herr⟩ := acceptance_simulation_clipped_of_fiber
    f L hb hinj hK (2*T) (by omega) Kf hKf hfib c hd hbd ε δ hε hδ
  refine ⟨J,hJ,F,hF,?_⟩
  have hset : (univ.filter (fun s : Coord K L → F2 =>
        ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
          ensembleAccept P U ψ w effect T (secretSigns (prefixTensor f L) s)|)) =
      (univ.filter (fun s : Coord K L → F2 =>
        ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
          ambientEval (secretSigns (prefixTensor f L) s) c|)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval]
    rfl
  rw [hset]
  exact herr

theorem quantum_zero_constant {I A E : Type*} [Fintype I] [LinearOrder I] [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Option I → E →ₗ[ℂ] E) (U : ℕ → E →ₗ[ℂ] E)
    (ψ : A → E) (w : A → ℝ) (effect : E →ₗ[ℂ] E)
    (hP : ∀ x a b, a ≠ b → inner ℂ (P a x) (P b x) = 0)
    (hsum : ∀ x, ∑ a, P a x = x)
    (hU : ∀ k x, ‖U k x‖ ≤ ‖x‖)
    (hψ : ∀ j, ‖ψ j‖ ≤ 1) (hE : ∀ x, ‖effect x‖ ≤ ‖x‖)
    (hpos : ∀ x, 0 ≤ (inner ℂ x (effect x)).re)
    (hw : ∀ j, 0 ≤ w j) (hm : ∑ j, w j = 1) :
    ∃ a : ℝ, ∀ x, ensembleAccept P U ψ w effect 0 x = a := by
  classical
  obtain ⟨c,hc,heval,hbd⟩ := quantum_ensemble_degree P U ψ w effect 0
    hP hsum hU hψ hE hpos hw hm
  refine ⟨c ∅,?_⟩
  intro x
  rw [show ensembleAccept P U ψ w effect 0 x = ambientEval x c from (heval x).symm]
  rw [ambientEval_def, Finset.sum_eq_single ∅]
  · simp [Nightfall.TensorCharacterV12.Selector.monomial]
  · intro S _ hS
    rw [hc S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)),zero_mul]
  · simp

end
end Nightfall.TC21
#print axioms Nightfall.TC21.quantum_simulation_of_fiber
#print axioms Nightfall.TC21.quantum_zero_constant
