import GEQuantumSliceOptimum
import GEParityPath

namespace Nightfall.GEv6.SliceCircuit
open Finset Nightfall.GEv6.ParityPath
open Nightfall.AllOrder.Quantum Nightfall.StructuralInformation.T2UniformParseval
noncomputable section
variable {U A : Type*} [AddCommGroup U] [Fintype U] [DecidableEq U]
  [Fintype A] [DecidableEq A]

def addressRows (label : A → ZMod 2 × U) := univ.image label

theorem frequency_in_word_ball (label : A → ZMod 2 × U) :
    ∀ t (b : Fin t → A), WordBall (addressRows label) t (pathFrequency label b) := by
  intro t
  induction t with
  | zero =>
    intro b
    exact ⟨[], by simp, by simp, by simp [pathFrequency]⟩
  | succ t ih =>
    intro b
    obtain ⟨l,hl,hr,hs⟩ := ih (fun i => b i.succ)
    refine ⟨label (b 0) :: l, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact mem_image.mpr ⟨b 0, mem_univ _, rfl⟩
      · exact hr x hh
    · rw [List.sum_cons, hs]
      change _ = ∑ j : Fin (t+1), label (b j)
      rw [Fin.sum_univ_succ]
      rfl

theorem query_ball_in_word_ball (label : A → ZMod 2 × U) (t : ℕ)
    (x : ZMod 2 × U) (hx : x ∈ queryBall label t) : WordBall (addressRows label) t x := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
  exact frequency_in_word_ball label t b

theorem parity_small_slice (hU : ∀ u : U, u+u=0) (label : A → ZMod 2 × U) (t : ℕ)
    (miss : ¬ WordBall (addressRows label) (t+t) (1,0)) : maxSliceSize label t ≤ 1 := by
  apply Finset.sup_le
  intro u _
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hc : ∀ i j : ZMod 2, i ≠ j → i+j=1 := by decide
  have he : (x,u)+(y,u) = ((1 : ZMod 2),(0 : U)) := Prod.ext (hc x y hxy) (hU u)
  exact miss ((word_ball_split _ t t _).mpr ⟨(x,u),(y,u),
    query_ball_in_word_ball label t _ (mem_filter.mp hx).2,
    query_ball_in_word_ball label t _ (mem_filter.mp hy).2, he⟩)

theorem quantum_parity_below_half_length {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (hU : ∀ u : U, u+u=0) (label : A → ZMod 2 × U)
    (P : A → E →ₗ[ℂ] E) (Ugate : ℕ → E →ₗ[ℂ] E) (ψ : E)
    (t : ℕ) (M : AddChar (ZMod 2) ℂ → E →ₗ[ℂ] F) (hM : CompleteMeasurement M)
    (hnorm : ∀ y z, ‖run P Ugate ψ t
      (fun _ a => sign y (label a).1 * sign z (label a).2)‖=1)
    (hrep : ∃ q, WordBall (addressRows label) q (1,0))
    (ht : t < (parityLength (addressRows label) (1,0) hrep + 1)/2) :
    actualQuantumRecovery label P Ugate ψ t M ≤ 1/2 := by
  have miss : ¬ WordBall (addressRows label) (t+t) (1,0) := by
    intro h
    have hle := (parity_length_iff _ _ hrep _).mp h
    omega
  have bound := actual_quantum_recovery_upper (by decide : ∀ w : ZMod 2, w+w=0) hU
    label P Ugate ψ t M hM hnorm
  have hc := parity_small_slice hU label t miss
  rw [ZMod.card] at bound
  push_cast at bound
  have hc' : (maxSliceSize label t : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith
end
end Nightfall.GEv6.SliceCircuit
