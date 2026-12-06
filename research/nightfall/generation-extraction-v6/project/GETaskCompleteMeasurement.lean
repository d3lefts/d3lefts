import GEQuantumSliceOptimum

namespace Nightfall.GEv6.SliceCircuit
open Finset
open Nightfall.GEv6
open Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
variable {W U A : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
  [AddCommGroup U] [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]

theorem padded_circuit_preserves_energy (hW : ∀ w : W,w+w=0)
    (hU : ∀ u : U,u+u=0) (label : A → W × U) (y : AddChar W ℂ)
    (z : AddChar U ℂ) (a0 : A) (c : W → ℂ) :
    ∀ (n : ℕ) (b : W → Fin n → A),
      energy (paddedCircuit label y z a0 c n b) = energy (embed c (fun _ => a0)) := by
  intro n
  induction n with
  | zero =>
      intro b
      rfl
  | succ n ih =>
      intro b
      rw [paddedCircuit,circuitStep,lookup_preserves_energy,
        phase_preserves_energy hW hU,lookup_preserves_energy,ih]

/-- Fourier measurement on the task register, without postselecting or
discarding the address register, is complete on the entire state space. -/
def fullRegisterOutcome (v : Register W A) (y : AddChar W ℂ) : ℝ :=
  ∑ a, ‖fourierOutcome (fun w => v w a) y‖^2

theorem full_register_fourier_complete (hW : ∀ w : W,w+w=0) (v : Register W A) :
    ∑ y, fullRegisterOutcome v y = energy v := by
  unfold fullRegisterOutcome energy
  rw [Finset.sum_comm]
  simp_rw [normalized_fourier_measurement hW]
  rw [Finset.sum_comm]

theorem padded_circuit_clean_address (label : A → W × U) (y : AddChar W ℂ)
    (z : AddChar U ℂ) (a0 : A) (c : W → ℂ) (n : ℕ) (b : W → Fin n → A)
    (w : W) (a : A) (ha : a ≠ a0) :
    paddedCircuit label y z a0 c n b w a = 0 := by
  rw [padded_circuit_output]
  simp [embed,ha]

/-- The same legal normalized t-query circuit wins with the optimum
probability at each secret, with a complete observable on all addresses. -/
theorem normalized_max_slice_protocol (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (a0 : A) (h0 : label a0 = 0) (n : ℕ) :
    ∃ (S : Finset W) (b : W → Fin n → A),
      energy (embed (uniformSlice S) (fun _ => a0)) = 1 ∧
      ∀ y : AddChar W ℂ, ∀ z : AddChar U ℂ,
        let v := paddedCircuit label y z a0 (uniformSlice S) n b
        energy v = 1 ∧ (∑ h, fullRegisterOutcome v h) = 1 ∧
          fullRegisterOutcome v y = (maxSliceSize label n : ℝ) / Fintype.card W := by
  obtain ⟨S,u,b,_,_,hE,h⟩ := max_slice_circuit_attains hW hU label a0 h0 n
  refine ⟨S,b,hE,?_⟩
  intro y z
  dsimp only
  have hn := (padded_circuit_preserves_energy hW hU label y z a0 (uniformSlice S) n b).trans hE
  refine ⟨hn,(full_register_fourier_complete hW _).trans hn,?_⟩
  unfold fullRegisterOutcome
  rw [Finset.sum_eq_single a0]
  · exact h y z
  · intro a _ ha
    have he : (fun w => paddedCircuit label y z a0 (uniformSlice S) n b w a) = 0 := by
      funext w
      exact padded_circuit_clean_address label y z a0 (uniformSlice S) n b w a ha
    rw [he]
    simp [fourierOutcome]
  · simp

end
end Nightfall.GEv6.SliceCircuit
