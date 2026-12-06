import GEKeyWordGram
import GEKeyOneCopyCap
import GEKeyPhysicalGram

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

/-- One strict cap, furnished by the original state, controls every
collective pair of centered operators after any number of copies. -/
theorem physical_all_copy_centered_covariance
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    let μ := quantumMaximalCorrelation ρ
    0 ≤ μ ∧ μ < 1 ∧
      ∀ (n : ℕ) (X : Sq (Fin n → I)) (Y : Sq (Fin n → J)),
      jointTrace (tensorCopies ρ n) X 1 = 0 →
      jointTrace (tensorCopies ρ n) 1 Y = 0 →
      ‖jointTrace (tensorCopies ρ n) X.conjTranspose Y‖ ≤
        μ * Real.sqrt (localEnergy (tensorCopies ρ n) (localLeft (J:=Fin n → J)) X) *
          Real.sqrt (localEnergy (tensorCopies ρ n) (localRight (I:=Fin n → I)) Y) := by
  dsimp only
  obtain ⟨s, A, hmem, ha, hA⟩ := faithful_left_coordinates ρ hρ ht
  obtain ⟨t, B, hnmem, hb, hB⟩ := faithful_right_coordinates ρ hρ ht
  let i0 : s := ⟨1,hmem⟩
  let j0 : t := ⟨1,hnmem⟩
  have hi : A i0 = 1 := ha i0
  have hj : B j0 = 1 := hb j0
  let μ := quantumMaximalCorrelation ρ
  obtain ⟨hμ, hμ1, hcap⟩ := physical_one_copy_centered_gram ρ hρ ht A B i0 j0 hi hj hA hB
  refine ⟨hμ,hμ1,?_⟩
  intro n X Y hx hy
  let i : Fin n → s := fun _ => i0
  let j : Fin n → t := fun _ => j0
  letI : Nonempty (Fin n → s) := ⟨i⟩
  letI : Nonempty (Fin n → t) := ⟨j⟩
  have hρn := tensorCopies_posDef hρ n
  let σ := tensorCopies ρ n
  have hLA := operator_words_left_gram ρ ht A hA n
  have hRB := operator_words_right_gram ρ ht B hB n
  obtain ⟨An,hAn⟩ := faithful_trace_basis_of_gram σ hρn faithful_left_linear
    localLeft_injective (operatorWords A n) hLA (word_basis_index_card A n)
  obtain ⟨Bn,hBn⟩ := faithful_trace_basis_of_gram σ hρn faithful_right_linear
    localRight_injective (operatorWords B n) hRB (word_basis_index_card B n)
  have hiN : An i = 1 := (hAn i).trans (operator_words_unit A i0 hi n)
  have hjN : Bn j = 1 := (hBn j).trans (operator_words_unit B j0 hj n)
  have hLA' (x y) : tracePair σ (localLeft (J:=Fin n → J) (An x))
      (localLeft (J:=Fin n → J) (An y)) = if x = y then 1 else 0 := by
    rw [hAn,hAn]
    exact hLA x y
  have hRB' (x y) : tracePair σ (localRight (I:=Fin n → I) (Bn x))
      (localRight (I:=Fin n → I) (Bn y)) = if x = y then 1 else 0 := by
    rw [hBn,hBn]
    exact hRB x y
  have hμ2 : μ^2 ≤ 1 := by
    calc
      μ^2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ hμ hμ1.le 2
      _ = 1 := by norm_num
  have hN := operator_words_gram_cap ρ ht A B j0 (μ^2) (sq_nonneg μ) hμ2 hcap n
  have hmatrix : traceCrossMatrix σ An Bn =
      operatorCross σ (operatorWords A n) (operatorWords B n) := by
    apply Matrix.ext
    intro x y
    change tracePair σ (localLeft (J:=Fin n → J) (An x)) (localRight (I:=Fin n → I) (Bn y)) = _
    rw [hAn, hBn]
    rfl
  have hReady : (centeredGramBound (constantCoordProjector j) (μ^2) -
      (traceCrossMatrix σ An Bn).conjTranspose * traceCrossMatrix σ An Bn).PosSemidef := by
    rw [hmatrix]
    exact hN
  exact physical_centered_covariance_of_gram σ An Bn i j hiN hjN hLA' hRB' μ hμ hReady X Y hx hy
end
end Nightfall.GEv6.FullRank
