import ExecutableCatalogue
import AffineCapture
import SupportAssembly

open scoped BigOperators
open Nightfall.FiniteClassification NumberField Module
namespace Nightfall.Flagship

variable {K J I D : Type} [Field K] [DecidableEq K] [Fintype J]
  [Fintype I] [DecidableEq I] [Fintype D]

variable [NumberField K]

def survivingIndex {m d : ℕ} (α : Fin m → Fin d → ℕ) (S : Finset (Fin d)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i => ∀ j : Fin d, j ∉ S → α i j = 0)

def indexOf {m : ℕ} (S : Finset (Fin m)) : Fin S.card ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

def executableSupportedCatalogue {m d : ℕ} (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (a : J → Fin m → K) (α : Fin m → Fin d → ℕ) (S : Finset (Fin d)) :
    Finset (LaurentPiece K S.card) :=
  let R := survivingIndex α S
  executableTorusCatalogue pb c (fun j i => a j (indexOf R i))
    (fun i j => α (indexOf R i) (indexOf S j))

theorem activeTerms_assemble {m d : ℕ} (α : Fin m → Fin d → ℕ)
    (S : Finset (Fin d)) (u : S → Kˣ) :
    activeTerms (affineMonomial α (assembleSupport S u)) = survivingIndex α S := by
  ext i
  simp only [activeTerms, survivingIndex, Finset.mem_filter, Finset.mem_univ,true_and]
  unfold affineMonomial
  rw [monomial_on_assembled_support]
  split_ifs with h
  · constructor
    · exact fun _ => h
    · intro _
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (Units.ne_zero _))
  · simp [h]

theorem executableSupportedCatalogue_exact {m d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (a : J → Fin m → K) (α : Fin m → Fin d → ℕ) (S : Finset (Fin d)) (u : S → Kˣ) :
    affineBinomialLocus (presentationRoots pb c) a (affineMonomial α (assembleSupport S u)) ↔
      ∃ p ∈ executableSupportedCatalogue pb c a α S,
        (fun i => (u (indexOf S i) : K)) ∈ p.points := by
  let R := survivingIndex α S
  let v := affineMonomial α (assembleSupport S u)
  let β := fun i j => α (indexOf R i) (indexOf S j)
  unfold affineBinomialLocus
  rw [activeTerms_assemble]
  change binomialLocus (presentationRoots pb c) (fun j (i : R) => a j i) (fun i => v i) ↔ _
  rw [← binomialLocus_reindex _ _ _ (indexOf R)]
  have hmono : (fun i : Fin R.card => v (indexOf R i)) =
      (fun i => (unitMonomial β (u ∘ indexOf S) i : K)) := by
    funext i
    have hi := (Finset.mem_filter.mp (indexOf R i).property).2
    unfold v affineMonomial
    rw [monomial_on_assembled_support, if_pos hi]
    simp only [unitMonomial, Units.coe_prod,Units.val_pow_eq_pow_val,Function.comp_apply,β]
    exact ((indexOf S).prod_comp (fun j : S => (u j : K) ^ α (indexOf R i) j)).symm
  change binomialLocus (presentationRoots pb c) (fun j i => a j (indexOf R i))
    (fun i => v (indexOf R i)) ↔ _
  rw [hmono]
  exact executableTorusCatalogue_exact pb c hc _ β (u ∘ indexOf S)

#print axioms executableSupportedCatalogue_exact
end Nightfall.Flagship
