import GEHermitianWeyl
import GECharacterClassCount
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Nightfall.GEv6.HermitianWeyl
open Finset Classical
open Nightfall.GEv6.LocalMove Nightfall.GEv6.WeylRank
noncomputable section
variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

theorem weyl_index_card : Fintype.card (Index C) = Fintype.card C ^ 2 := by
  have hdual : Fintype.card (Module.Dual (ZMod 2) C) = Fintype.card C := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) C),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := C),
      Nightfall.GEv6.CharacterClassCount.dual_dimension]
  change Fintype.card (C × Module.Dual (ZMod 2) C) = _
  rw [Fintype.card_prod, hdual, pow_two]

def hermBasis : Module.Basis (Index C) ℂ (Matrix C C ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (herm_independent C) (by
    rw [weyl_index_card, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two])

theorem hermBasis_apply (a : Index C) : hermBasis C a = herm C a := by
  simp [hermBasis]

theorem coordinate_pairing (a : Index C) (B : Matrix C C ℂ) :
    hs C (herm C a) B = (hermBasis C).repr B a * (Fintype.card C : ℂ) := by
  have he := congrArg (hsL C (herm C a)) ((hermBasis C).sum_repr B)
  simp only [map_sum, map_smul, hsL_apply, hermBasis_apply, hs_herm, smul_eq_mul] at he
  symm
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite] using he

/-- The real span of the missing Hermitian Weyl operators consists exactly
of the self-adjoint directions invisible to every accessible Weyl test. -/
theorem mem_invisible_span_iff (S : Finset (Index C)) (B : Matrix C C ℂ) :
    B ∈ hermRealSpan C Sᶜ ↔ B.conjTranspose = B ∧
      ∀ a ∈ S, hs C (herm C a) B = 0 := by
  classical
  constructor
  · intro hB
    refine ⟨hermRealSpan_selfAdjoint C _ _ hB, ?_⟩
    intro a ha
    have hker : hermRealSpan C Sᶜ ≤ LinearMap.ker ((hsL C (herm C a)).restrictScalars ℝ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change hs C (herm C a) (herm C i.val) = 0
      have hne : a ≠ i.val := by
        intro he
        exact (mem_compl.mp i.property) (he ▸ ha)
      rw [hs_herm, if_neg hne]
    exact hker hB
  · rintro ⟨hB, hv⟩
    let e := hermBasis C
    rw [← e.sum_repr B]
    apply Submodule.sum_mem
    intro i _
    have hcoord := coordinate_pairing C i B
    change hs C (herm C i) B = e.repr B i * (Fintype.card C : ℂ) at hcoord
    have hc : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [show e i = herm C i from hermBasis_apply C i]
    by_cases hi : i ∈ S
    · have hz := (mul_eq_zero.mp (hcoord.symm.trans (hv i hi))).resolve_right hc
      simp [hz]
    · have hh := hs_herm_real C i B hB
      rw [hcoord] at hh
      have hr : ((e.repr B i).re : ℂ) = e.repr B i := by
        apply mul_right_cancel₀ hc
        simpa [Complex.mul_re] using hh
      rw [← hr]
      change (e.repr B i).re • herm C i ∈ hermRealSpan C Sᶜ
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, mem_compl.mpr hi⟩, rfl⟩)

theorem invisible_hermitian_dimension (k : ℕ) :
    Module.finrank ℝ (hermRealSpan C (adm C k)ᶜ) =
      Fintype.card C ^ 2 - (adm C k).card := by
  rw [herm_real_finrank, Finset.card_compl, weyl_index_card]

end
end Nightfall.GEv6.HermitianWeyl
