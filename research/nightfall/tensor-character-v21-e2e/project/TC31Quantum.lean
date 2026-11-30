import TC31Simulation
import TensorSeparation

namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.AllOrder Nightfall.AllOrder.Quantum
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval)
open Nightfall.TensorCharacterV12.Wave4 (prefixTensor Coord)
open Nightfall.TensorCharacterV21 (F2 secretSigns querySign)
noncomputable section
set_option maxHeartbeats 30000000

theorem actual_quantum_simulation {I K A E : Type*}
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
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ J : Finset I, J.card ≤ min (Fintype.card I)
        ⌊(B31 L (Qn K) (2*T):ℝ)*(2*((2*T:ℕ):ℝ)^2*3^(2*T-1)*W31 (2*T))^2/(ε^2*δ)⌋₊ ∧
      ∃ F : (J → Bool) → ℝ, (∀ y, 0 ≤ F y ∧ F y ≤ 1) ∧
      ((univ.filter (fun s : Coord K L → F2 =>
        ε < |F (fun i => secretSigns (prefixTensor f L) s i.val) -
          ensembleAccept P U ψ w effect T (secretSigns (prefixTensor f L) s)|)).card : ℝ) ≤
        δ*(Fintype.card (Coord K L → F2) : ℝ) := by
  classical
  obtain ⟨c,hc,heval,hbd⟩ := quantum_ensemble_degree P U ψ w effect T
    hP hsum hU hψ hE hpos hw hm
  have hd : Degree c (2*T) := by simpa [two_mul] using hc
  obtain ⟨J,hJ,F,hF,herr⟩ := actual_acceptance_clipped
    (prefixTensor f L) (2*T) (by omega) (B31 L (Qn K) (2*T))
    (B31_pos _ _ _) (fun z => primitive_fiber_sharp f L hb hinj hK (2*T) (by omega) z)
    c hd hbd ε δ hε hδ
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


theorem quantum_numerator_poly (Q T : ℕ) (hT : 1≤T) :
    ∃ C : ℝ,0≤C ∧ ∀ L : ℕ,1≤L →
      (B31 L Q (2*T):ℝ)*(2*((2*T:ℕ):ℝ)^2*3^(2*T-1)*W31 (2*T))^2≤
        C*(L:ℝ)^(2*T-1) := query_numerator_poly Q (2*T) (by omega)

end
end Nightfall.TC31
#print axioms Nightfall.TC31.actual_quantum_simulation
#print axioms Nightfall.TC31.quantum_numerator_poly
#print axioms Nightfall.TC21.quantum_zero_constant
#print axioms Nightfall.TC21.tensor_code_separation
#print axioms Nightfall.TC21.tensor_gap_polynomial
