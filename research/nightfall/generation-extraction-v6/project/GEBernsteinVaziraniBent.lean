import GEBernsteinVaziraniReadout

namespace Nightfall.GEv6.OneQuery
open Finset Nightfall.GEv6 Nightfall.StructuralInformation.T2UniformParseval
open Nightfall.PaperVIIAffinePosterior
open Classical
noncomputable section
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

theorem uniform_bv_overlap (v : V) :
    overlap (bvUniformWeight (V := V)) translateEquiv v = 1 := by
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; positivity
  have hh : harmonic (1/N) (1/N) = 1/N := by
    unfold harmonic
    field_simp
    <;> ring
  unfold overlap bvUniformWeight
  change (∑ _ : V, harmonic (1/N) (1/N)) = 1
  simp only [hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change N * (1/N) = 1
  field_simp

theorem uniform_bv_entropy_bits (m : ℕ) (hD : Module.finrank (ZMod 2) V = 2*m) :
    entropy (bvUniformWeight (V := V)) / Real.log 2 = (2*m : ℕ) := by
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : Fintype.card V = 2^(2*m) := by
    simpa [hD] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := V))
  have hh : entropy (bvUniformWeight (V := V)) = Real.log N := by
    unfold entropy bvUniformWeight
    change (∑ _ : V, Real.negMulLog (1/N)) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * Real.negMulLog (1/N) = Real.log N
    rw [Real.negMulLog, Real.log_div (by norm_num) hN.ne', Real.log_one, zero_sub]
    field_simp
    <;> ring
  rw [hh]
  change Real.log (Fintype.card V : ℝ) / Real.log 2 = _
  rw [hC,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hh2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

theorem actual_bv_bent_leaf_floor (t : Tree (ZMod 2) V) (r m : ℕ)
    (hr : ∀ s, (trace t s).length ≤ r) (hm : r+2 ≤ m)
    (accepts : AddChar V ℂ → Bool) (c : V → ℝ)
    (hfourier : ∀ s, polynomial univ c s = 2 * (if accepts s then 1 else 0) - 1)
    (hB : ∀ v, |c v| ≤ 1 / (2 : ℝ)^m) (s : Secret (ZMod 2) V) :
    let M := compress walshTransition (acceptedWalshDiagonal accepts)
    IsEffect M ∧ (15/64:ℝ) ≤ postVar (pathSpan t s)
      (acceptance bvUniformWeight M) (binarySecretCharacter s) := by
  intro M
  refine ⟨walsh_classification_effect accepts, ?_⟩
  have haccept : acceptance bvUniformWeight M =
      (fun t : AddChar V ℂ => if accepts t then (1:ℝ) else 0) :=
    funext (walsh_acceptance_is_exact_bit accepts)
  rw [haccept]
  exact bent_actual_adaptive_leaf_variance t r m hr hm _ (by intro x; split_ifs <;> simp)
    c hfourier hB s

end
end Nightfall.GEv6.OneQuery
