import GEImportedFiniteGrothendieck
import GEQuadraticVectorDiagonal
import GEQuadraticPhysicalEffect

namespace Nightfall.GEv6.QuadraticTransfer
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Turn finite-array vectors into the exact Euclidean vectors used by
the imported Krivine theorem. This adapter does not posit factorization. -/
theorem finite_vector_bound_from_krivine (M : Matrix I I ℝ) :
    finiteVectorBound M (PaperLib.Matrix.krivineConst * PaperLib.Matrix.signBilinearNorm M) := by
  intro T fT u v hu hv
  let e := Fintype.equivFin T
  let U : I → EuclideanSpace ℝ (Fin (Fintype.card T)) := fun i =>
    WithLp.toLp 2 (fun j => u i (e.symm j))
  let V : I → EuclideanSpace ℝ (Fin (Fintype.card T)) := fun i =>
    WithLp.toLp 2 (fun j => v i (e.symm j))
  have hsum (f : T → ℝ) :
      (∑ j : Fin (Fintype.card T), f (e.symm j)) = ∑ t,f t :=
    Equiv.sum_comp e.symm f
  have hU (i : I) : ‖U i‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ j,‖u i (e.symm j)‖^2) ≤ 1
    simp only [Real.norm_eq_abs,sq_abs]
    rw [hsum (fun t => u i t^2)]
    simpa using Real.sqrt_le_sqrt (hu i)
  have hV (i : I) : ‖V i‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    change Real.sqrt (∑ j,‖v i (e.symm j)‖^2) ≤ 1
    simp only [Real.norm_eq_abs,sq_abs]
    rw [hsum (fun t => v i t^2)]
    simpa using Real.sqrt_le_sqrt (hv i)
  have hUV (i j : I) : inner ℝ (U i) (V j) = ∑ t,u i t*v j t := by
    simpa [U,V,PiLp.inner_apply,mul_comm] using hsum (fun t => u i t*v j t)
  simpa only [hUV] using PaperLib.Matrix.finite_vector_grothendieck M
    (Fintype.card T) U V hU hV

theorem sign_norm_realization (M : Matrix I I ℝ) (hM : ∀ i j,M i j = M j i)
    (B : ℝ) (hB : 0 ≤ B) (hN : PaperLib.Matrix.signBilinearNorm M ≤ B) :
    ∃ w : I → ℝ, (∀ i,0 < w i) ∧ (∑ i,w i=1) ∧
      ∃ K : I → I → ℂ, Nightfall.GEv6.OneQuery.IsEffect K ∧
        ∀ x : I → ℝ, (∀ i,x i^2=1) →
          (Nightfall.GEv6.OneQuery.qform K (fun i => (signedAmplitude w x i : ℂ))).re =
            (1+qbilin M x x/(PaperLib.Matrix.krivineConst*B+1))/2 := by
  have hK := PaperLib.Matrix.krivineConst_pos
  let C := PaperLib.Matrix.krivineConst*B
  have hC : 0 ≤ C := mul_nonneg hK.le hB
  have hv : finiteVectorBound M C := by
    intro T fT u v hu hv
    exact (finite_vector_bound_from_krivine M T u v hu hv).trans
      (mul_le_mul_of_nonneg_left hN hK.le)
  obtain ⟨d,hd,htrace,hdom⟩ := vector_bound_yields_diagonal M C hC hv
  obtain ⟨w,hw,hw1,W,hs,hform,hr⟩ :=
    bounded_diagonal_real_query d C hC hd htrace.le M hM hdom
  refine ⟨w,hw,hw1,complexifyEffect (realQueryEffect W true),
    real_query_effect_is_physical W hs hform,?_⟩
  intro x hx
  obtain ⟨huni,heval⟩ := hr x hx
  rw [real_query_actual_acceptance w W x huni,heval]

end
end Nightfall.GEv6.QuadraticTransfer
