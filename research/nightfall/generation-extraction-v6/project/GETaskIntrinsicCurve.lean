import GETaskLargestAmbient
import GETaskCompleteMeasurement

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6.SliceCircuit
open Nightfall.AllOrder.Quantum
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section

variable {V A : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

theorem char_two_task_add (v : V) : v+v=0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2)=0 by decide, zero_smul]

def intrinsicTaskSlice (W : Submodule (ZMod 2) V) [Fintype W]
    (label : A → V) (n : ℕ) : ℕ :=
  (Finset.univ : Finset V).sup (fun z => (Finset.univ.filter
    (fun w : W => (w : V) + z ∈ ambientQueryBall label n)).card)

def intrinsicTaskLaws (W : Submodule (ZMod 2) V) [Fintype W]
    (label : A → V) (n : ℕ) (eps : ℝ) (P : W × V → ℝ) : Prop :=
  (∀ v, 0 ≤ P v) ∧ (∑ v, P v = 1) ∧
  (∀ x, ∑ z, P (x,z) = (Fintype.card W : ℝ)⁻¹) ∧
  1 - eps ≤ eventMass
    (fun v : W × V => decide ((v.1 : V) + v.2 ∈ ambientQueryBall label n)) true P

variable (W U : Submodule (ZMod 2) V) [Fintype W] [Fintype U]
  [DecidableEq W] [DecidableEq U]

theorem intrinsic_slice_eq (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V) (n : ℕ) :
    largestAmbientSlice e label n = intrinsicTaskSlice W label n := by
  simp only [largestAmbientSlice,intrinsicTaskSlice,he,Submodule.coe_zero,add_zero]

theorem intrinsic_law_eq (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V) (n : ℕ)
    (eps : ℝ) (P : W × V → ℝ) :
    AmbientFeasible e label n eps P = intrinsicTaskLaws W label n eps P := by
  simp only [AmbientFeasible,intrinsicTaskLaws,he,Submodule.coe_zero,add_zero]

theorem intrinsic_task_classical_curve (label : A → V) (a0 : A)
    (h0 : label a0=0) (n : ℕ) (eps : ℝ) (heps : 0 ≤ eps) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / Fintype.card W
    IsLeast {c : ℝ | ∃ P, intrinsicTaskLaws W label n eps P ∧ ambientPriceBits P = c}
      (binaryKL (max p (1-eps)) p / Real.log 2) ∧
    IsLeast {c : ℝ | ∃ P, intrinsicTaskLaws W label n 0 P ∧ ambientPriceBits P = c}
      (-Real.log p / Real.log 2) := by
  classical
  obtain ⟨U,e,he⟩ := task_subspace_has_additive_split W
  letI : Fintype U := Fintype.ofFinite U
  have h := first_principles_ambient_task_price e label a0 h0 n eps heps
  have hzero := first_principles_ambient_zero_failure e label a0 h0 n
  simp only [intrinsic_law_eq W U e he,intrinsic_slice_eq W U e he] at h hzero
  exact ⟨h,hzero⟩

theorem intrinsic_task_normalized_attainment (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V)
    (a0 : A) (h0 : label a0=0) (n : ℕ) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / Fintype.card W
    ∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ y : AddChar W ℂ, ∀ z : AddChar U ℂ,
        let v := paddedCircuit (fun a => e.symm (label a)) y z a0 (uniformSlice S) n b
        energy v = 1 ∧ (∑ h, fullRegisterOutcome v h) = 1 ∧ fullRegisterOutcome v y = p := by
  have h := normalized_max_slice_protocol (fun w : W => char_two_task_add w)
    (fun u : U => char_two_task_add u) (fun a => e.symm (label a)) a0 (by simp [h0]) n
  simpa only [← actual_largest_slice_eq e label n,intrinsic_slice_eq W U e he] using h

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem intrinsic_task_quantum_upper (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V)
    (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) (hM : CompleteMeasurement M)
    (hnorm : ∀ (y : AddChar W ℂ) (z : AddChar U ℂ), ‖run P gate ψ n
      (fun _ a => sign y (e.symm (label a)).1 * sign z (e.symm (label a)).2)‖=1) :
    actualQuantumRecovery (fun a => e.symm (label a)) P gate ψ n M ≤
      (intrinsicTaskSlice W label n : ℝ) / Fintype.card W := by
  have h := actual_quantum_recovery_upper (fun w : W => char_two_task_add w)
    (fun u : U => char_two_task_add u) (fun a => e.symm (label a)) P gate ψ n M hM hnorm
  simpa only [← actual_largest_slice_eq e label n,intrinsic_slice_eq W U e he] using h

end
end Nightfall.GEv6.TaskPricing
