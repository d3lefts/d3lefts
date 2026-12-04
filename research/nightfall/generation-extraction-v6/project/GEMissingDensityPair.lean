import GEHermitianWeyl
import GEActualLocalSpan

namespace Nightfall.GEv6.HermitianWeyl
open Finset Classical
open scoped ComplexOrder
open Nightfall.GEv6.LocalMove Nightfall.GEv6.WeylRank Nightfall.GEv6.ActualLocalSpan
noncomputable section

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

theorem missing_local_density_pair (k : ℕ) (a : Index C) (ha : a ∉ adm C k) :
    ∃ ρ σ : Matrix C C ℂ, ρ.PosSemidef ∧ σ.PosSemidef ∧
      ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      ∀ B ∈ Submodule.span ℂ (allLocal C k), hs C ρ B = hs C σ B := by
  classical
  obtain ⟨hn, hself, hsq, hmiss⟩ := missing_herm_direction C k a ha
  let H := herm C a
  let A : Matrix C C ℂ := 1 + H
  let d : ℝ := (Fintype.card C : ℝ)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hgram : A.conjTranspose * A = (2 : ℝ) • A := by
    dsimp [A,H]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hself]
    simp only [add_mul, mul_add, one_mul, mul_one, hsq, two_smul]
    abel
  have hpos := Matrix.posSemidef_conjTranspose_mul_self A
  rw [hgram] at hpos
  have hposA := hpos.smul (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul] at hposA
  have htrace : Matrix.trace H = 0 := missing_herm_traceless C k a ha
  have ht : Matrix.trace A = (Fintype.card C : ℂ) := by
    simp [A, Matrix.trace_add, htrace]
  have hdcard : (d : ℂ) * (Fintype.card C : ℂ) = 1 := by
    dsimp [d]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := C))
  refine ⟨d • A, d • (1 : Matrix C C ℂ), hposA.smul hd.le,
    Matrix.PosSemidef.one.smul hd.le, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, ht, Complex.real_smul, hdcard]
  · simpa [Matrix.trace_smul, Complex.real_smul] using hdcard
  · intro he
    have he' := congrArg (fun M : Matrix C C ℂ => d⁻¹ • M) he
    simp only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] at he'
    apply hn
    change (1 : Matrix C C ℂ) + H = 1 at he'
    exact add_left_cancel (he'.trans (add_zero _).symm)
  · intro B hB
    rw [allLocal_span_eq_pauli] at hB
    have hz := hmiss B hB
    have hlin : hs C A B = hs C (1 : Matrix C C ℂ) B + hs C H B := by
      unfold hs A
      simp [Matrix.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    change hs C ((d:ℂ) • A) B = hs C ((d:ℂ) • (1 : Matrix C C ℂ)) B
    rw [hs_smul_first, hs_smul_first, hlin, hz, add_zero]

end
end Nightfall.GEv6.HermitianWeyl
