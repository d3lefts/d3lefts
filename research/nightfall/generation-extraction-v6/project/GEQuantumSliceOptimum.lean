import GEQuantumSliceCircuit

/-! The exact maximum slice controls every actual normalized circuit.
The maximum is attained by the explicit reversible-register circuit.
The lower-bound model uses arbitrary complex linear measurement
amplitudes satisfying completeness, not a prescribed Fourier measurement. -/
namespace Nightfall.GEv6.SliceCircuit
open Finset
open Nightfall.GEv6
open Nightfall.StructuralInformation.T2UniformParseval
open Nightfall.AllOrder.Quantum
section
variable {W U A : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
  [AddCommGroup U] [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]

noncomputable def maxSliceSize (label : A → W × U) (t : ℕ) : ℕ :=
  (Finset.univ : Finset U).sup (fun u => (taskSlice (queryBall label t) u).card)

theorem slice_le_max (label : A → W × U) (t : ℕ) (u : U) :
    (taskSlice (queryBall label t) u).card ≤ maxSliceSize label t := by
  unfold maxSliceSize
  exact Finset.le_sup (f := fun u : U => (taskSlice (queryBall label t) u).card)
    (Finset.mem_univ u)

theorem max_slice_attains (label : A → W × U) (t : ℕ) :
    ∃ u : U, (taskSlice (queryBall label t) u).card = maxSliceSize label t := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image (Finset.univ : Finset U)
    (fun u => (taskSlice (queryBall label t) u).card) ⟨0,Finset.mem_univ _⟩
  refine ⟨u,le_antisymm (slice_le_max label t u) ?_⟩
  unfold maxSliceSize
  exact Finset.sup_le hu

theorem zero_in_query_ball (label : A → W × U) (a0 : A) (h0 : label a0=0) (t : ℕ) :
    (0,0) ∈ queryBall label t := by
  apply Finset.mem_image.mpr
  refine ⟨fun _ => a0,Finset.mem_univ _,?_⟩
  simp [pathFrequency,h0] <;> rfl

theorem max_slice_positive (label : A → W × U) (a0 : A) (h0 : label a0=0) (t : ℕ) :
    0 < maxSliceSize label t := by
  have hm : (0 : W) ∈ taskSlice (queryBall label t) (0 : U) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero_in_query_ball label a0 h0 t⟩
  exact (Finset.card_pos.mpr ⟨0,hm⟩).trans_le (slice_le_max label t 0)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

noncomputable def actualQuantumRecovery (label : A → W × U)
    (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E) (ψ : E) (t : ℕ)
    (M : AddChar W ℂ → E →ₗ[ℂ] F) : ℝ :=
  (∑ y : AddChar W ℂ, ∑ z : AddChar U ℂ,
    ‖M y (run P Ugate ψ t (fun _ a => sign y (label a).1 * sign z (label a).2))‖^2) /
      ((Fintype.card W : ℝ)*(Fintype.card U : ℝ))

theorem actual_quantum_recovery_upper (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E)
    (ψ : E) (t : ℕ) (M : AddChar W ℂ → E →ₗ[ℂ] F)
    (hM : CompleteMeasurement M)
    (hnorm : ∀ y z, ‖run P Ugate ψ t
      (fun _ a => sign y (label a).1 * sign z (label a).2)‖=1) :
    actualQuantumRecovery label P Ugate ψ t M ≤
      (maxSliceSize label t : ℝ)/Fintype.card W := by
  unfold actualQuantumRecovery
  simp_rw [query_frequency_expansion hW hU label P Ugate ψ t]
  change averageRecovery (queryCoefficient label P Ugate ψ t) M ≤ _
  apply quantum_recovery_upper hW hU (queryBall label t) _
  · exact query_coefficient_support label P Ugate ψ t
  · intro y z
    rw [← query_frequency_expansion hW hU label P Ugate ψ t y z]
    exact hnorm y z
  · exact slice_le_max label t
  · exact hM

theorem max_slice_circuit_attains (hW : ∀ w : W,w+w=0) (hU : ∀ u : U,u+u=0)
    (label : A → W × U) (a0 : A) (h0 : label a0=0) (t : ℕ) :
    ∃ (S : Finset W) (u : U) (b : W → Fin t → A),
      S = taskSlice (queryBall label t) u ∧ S.card = maxSliceSize label t ∧
      energy (embed (uniformSlice S) (fun _ => a0))=1 ∧
      ∀ (y : AddChar W ℂ) (z : AddChar U ℂ),
        ‖fourierOutcome (fun w => paddedCircuit label y z a0 (uniformSlice S) t b w a0) y‖^2 =
          (maxSliceSize label t : ℝ)/Fintype.card W := by
  obtain ⟨u,hu⟩ := max_slice_attains label t
  let S := taskSlice (queryBall label t) u
  have hS : S.Nonempty := Finset.card_pos.mp (by
    change 0 < (taskSlice (queryBall label t) u).card
    rw [hu]
    exact max_slice_positive label a0 h0 t)
  have hs : ∀ w ∈ S,(w,u) ∈ queryBall label t := by
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  obtain ⟨b,hb⟩ := actual_slice_paths_attain hW hU label S hS u a0 t hs
  refine ⟨S,u,b,rfl,hu,slice_input_normalized S hS a0,?_⟩
  intro y z
  rw [← hu]
  exact hb y z

end
end Nightfall.GEv6.SliceCircuit
