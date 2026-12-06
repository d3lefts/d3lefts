import GETaskIntrinsicCurve
import GETaskAmbientSecret
import Mathlib.FieldTheory.Finiteness

namespace Nightfall.GEv6.TaskPricing
open Finset
open Nightfall.GEv6.SliceCircuit
open Nightfall.AllOrder.Quantum
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
variable {V A : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

theorem binary_subspace_card (W : Submodule (ZMod 2) V) [Fintype W] :
    Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
  simpa using (Module.card_eq_pow_finrank (K := ZMod 2) (V := W))

variable (W U : Submodule (ZMod 2) V) [Fintype W] [Fintype U]
  [DecidableEq W] [DecidableEq U]

def fullOracleStep (label : A → V) (s : AddChar V ℂ) (a0 : A)
    (b : W → A) (v : Register W A) : Register W A :=
  lookupGate a0 b (fun w a => sign s (label a) • lookupGate a0 b v w a)

def fullOracleCircuit (label : A → V) (s : AddChar V ℂ) (a0 : A) (c : W → ℂ) :
    (n : ℕ) → (W → Fin n → A) → Register W A
  | 0,_ => embed c (fun _ => a0)
  | n+1,b => fullOracleStep W label s a0 (fun w => b w 0)
      (fullOracleCircuit label s a0 c n (fun w j => b w j.succ))

theorem full_oracle_circuit_eq (e : (W × U) ≃+ V) (label : A → V)
    (s : AddChar V ℂ) (a0 : A) (c : W → ℂ) :
    ∀ (n : ℕ) (b : W → Fin n → A),
      fullOracleCircuit W label s a0 c n b =
        paddedCircuit (fun a => e.symm (label a)) (taskCharacterSplit e s).1
          (taskCharacterSplit e s).2 a0 c n b := by
  intro n
  induction n with
  | zero =>
    intro b
    rfl
  | succ n ih =>
    intro b
    rw [fullOracleCircuit,paddedCircuit,ih]
    unfold fullOracleStep circuitStep phaseGate
    simp_rw [← ambient_phase_eq_split e char_two_task_add s]

theorem actual_ambient_task_attainment (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V)
    (a0 : A) (h0 : label a0=0) (n : ℕ) :
    let p : ℝ := (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W
    ∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ s : AddChar V ℂ,
        let v := fullOracleCircuit W label s a0 (uniformSlice S) n b
        energy v = 1 ∧ (∑ h, fullRegisterOutcome v h) = 1 ∧
          fullRegisterOutcome v (restrictTaskCharacter e s) = p := by
  have h := intrinsic_task_normalized_attainment W U e he label a0 h0 n
  obtain ⟨S,b,hE,h⟩ := h
  refine ⟨S,b,hE,?_⟩
  intro s
  have hs := h (taskCharacterSplit e s).1 (taskCharacterSplit e s).2
  rw [← full_oracle_circuit_eq W U e label s a0 (uniformSlice S) n b] at hs
  have hrestrict : (taskCharacterSplit e s).1 = restrictTaskCharacter e s := rfl
  rw [hrestrict] at hs
  simpa only [binary_subspace_card W,Nat.cast_pow,Nat.cast_ofNat] using hs

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem actual_ambient_task_upper (e : (W × U) ≃+ V)
    (he : ∀ w u, e (w,u) = (w : V)+(u : V)) (label : A → V)
    (P : A → E →ₗ[ℂ] E) (gate : ℕ → E →ₗ[ℂ] E) (ψ : E) (n : ℕ)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) (hM : CompleteMeasurement M)
    (hnorm : ∀ s : AddChar V ℂ, ‖run P gate ψ n (fun _ a => sign s (label a))‖=1) :
    ambientQuantumRecovery e label P gate ψ n M ≤
      (intrinsicTaskSlice W label n : ℝ) / 2^Module.finrank (ZMod 2) W := by
  rw [ambient_average_eq_split e char_two_task_add]
  have hsplit (y : AddChar W ℂ) (z : AddChar U ℂ) :
      ‖run P gate ψ n
        (fun _ a => sign y (e.symm (label a)).1 * sign z (e.symm (label a)).2)‖ = 1 := by
    let s := (taskCharacterSplit e).symm (y,z)
    have hs (v : V) : sign s v =
        sign y (e.symm v).1 * sign z (e.symm v).2 := by
      simpa only [s,Equiv.apply_symm_apply] using ambient_phase_eq_split e char_two_task_add s v
    simpa only [hs] using hnorm s
  simpa only [binary_subspace_card W,Nat.cast_pow,Nat.cast_ofNat] using
    intrinsic_task_quantum_upper W U e he label P gate ψ n M hM hsplit

end
end Nightfall.GEv6.TaskPricing
