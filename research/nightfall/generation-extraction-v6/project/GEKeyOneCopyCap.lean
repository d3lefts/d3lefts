import GEKeyCovarianceMatrix
import GEKeyGramAssemble

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J U V : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
variable [Nonempty I] [Nonempty J]

theorem full_rank_quantum_maximal_correlation_nonnegative (ρ : Sq (I × J))
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) : 0 ≤ quantumMaximalCorrelation ρ := by
  obtain ⟨m, _, hm⟩ := manuscript_faithful_maximal_correlation_lt_one ρ hρ ht
  have hbd : BddAbove (insert 0 (maximalCorrelationValues ρ)) := by
    refine ⟨max 0 m, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_max_left _ _
    · obtain ⟨X,Y,hX,_,hXX,hYY,rfl⟩ := hz
      exact (hm X Y hX hXX hYY).trans (le_max_right _ _)
  unfold quantumMaximalCorrelation
  exact le_csSup hbd (Set.mem_insert _ _)

/-- The strict cap used for tensorization comes from the manuscript's
actual normalized covariance optimization, not an assumed numerical bound. -/
theorem physical_one_copy_centered_gram (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J))
    (i0 : U) (j0 : V) (ha : A i0 = 1) (hb : B j0 = 1)
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
      if i = j then 1 else 0)
    (hB : ∀ i j, tracePair ρ (localRight (I:=I) (B i)) (localRight (I:=I) (B j)) =
      if i = j then 1 else 0) :
    let μ := quantumMaximalCorrelation ρ
    let M := traceCrossMatrix ρ A B
    0 ≤ μ ∧ μ < 1 ∧
      (centeredGramBound (constantCoordProjector j0) (μ^2) - M.conjTranspose * M).PosSemidef := by
  dsimp only
  let μ := quantumMaximalCorrelation ρ
  let M := traceCrossMatrix ρ A B
  have hμ : 0 ≤ μ := full_rank_quantum_maximal_correlation_nonnegative ρ hρ ht
  have hμ1 : μ < 1 := full_rank_quantum_maximal_correlation_lt_one ρ hρ ht
  obtain ⟨hrow, hcol⟩ := trace_cross_constant_row_column ρ A B i0 j0 ha hb hA hB
  refine ⟨hμ, hμ1,
    centered_gram_psd_of_centered_energy M i0 j0 hrow hcol (μ^2) (sq_nonneg μ) ?_⟩
  exact centered_cross_gram_from_covariance M i0 j0 hrow μ hμ
    (born_covariance_cross_coordinates ρ hρ ht A B i0 j0 ha hb hA hB)
end
end Nightfall.GEv6.FullRank
