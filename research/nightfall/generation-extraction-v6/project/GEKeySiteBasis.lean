import GEKeyProductCoordinates
import GEKeyCoordinateForm
import Mathlib.LinearAlgebra.Matrix.StdBasis

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {D I J U V : Type*}
variable [Fintype D] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq D] [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

def splitLocalEquiv (D : Type*) (n : ℕ) : (Fin (n+1) → D) ≃ D × (Fin n → D) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  right_inv p := by
    rcases p with ⟨a,x⟩
    simp

theorem local_site_product_identity (D : Type*) [Fintype D] [DecidableEq D] (n : ℕ) :
    localSiteProduct (1 : Sq D) (1 : Sq (Fin n → D)) = (1 : Sq (Fin (n+1) → D)) := by
  change ((1 : Sq D) ⊗ₖ (1 : Sq (Fin n → D))).submatrix
      (splitLocalEquiv D n) (splitLocalEquiv D n) = _
  rw [Matrix.one_kronecker_one]
  apply Matrix.ext
  intro i j
  change (1 : Sq (D × (Fin n → D))) (splitLocalEquiv D n i) (splitLocalEquiv D n j) =
    (1 : Sq (Fin (n+1) → D)) i j
  simp [Matrix.one_apply, (splitLocalEquiv D n).injective.eq_iff]

theorem square_operator_finrank (D : Type*) [Fintype D] :
    Module.finrank ℂ (Sq D) = Fintype.card D ^ 2 := by
  rw [Module.finrank_eq_card_basis (Matrix.stdBasis ℂ D D), Fintype.card_prod, pow_two]

theorem product_basis_index_card (n : ℕ)
    (A : Module.Basis U ℂ (Sq D)) (B : Module.Basis V ℂ (Sq (Fin n → D))) :
    Fintype.card (U × V) = Module.finrank ℂ (Sq (Fin (n+1) → D)) := by
  have hd := Fintype.card_congr (splitLocalEquiv D n)
  rw [Fintype.card_prod] at hd
  rw [Fintype.card_prod, ← Module.finrank_eq_card_basis A, ← Module.finrank_eq_card_basis B,
    square_operator_finrank D, square_operator_finrank (Fin n → D),
    square_operator_finrank (Fin (n+1) → D), hd, mul_pow]

/-- Products of local trace-orthonormal operators form a basis of all
collective operators, rather than an ansatz restricted to product measurements. -/
theorem tensor_copies_left_site_basis [Nonempty J] [Nonempty U] [Nonempty V]
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (n : ℕ)
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq (Fin n → I)))
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
       if i = j then 1 else 0)
    (hB : ∀ i j, tracePair (tensorCopies ρ n)
        (localLeft (J:=Fin n → J) (B i)) (localLeft (J:=Fin n → J) (B j)) =
       if i = j then 1 else 0) :
    ∃ b : Module.Basis (U × V) ℂ (Sq (Fin (n+1) → I)),
      ∀ i, b i = localSiteProduct (A i.1) (B i.2) := by
  apply faithful_trace_basis_of_gram _ (tensorCopies_posDef hρ (n+1))
    faithful_left_linear localLeft_injective
  · intro i j
    change tracePair (tensorCopies ρ (n+1))
        (localLeft (J:=Fin (n+1) → J) (localSiteProduct (A i.1) (B i.2)))
        (localLeft (J:=Fin (n+1) → J) (localSiteProduct (A j.1) (B j.2))) = _
    rw [tensor_copies_site_left_gram, hA, hB]
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    by_cases h1 : i = j <;> by_cases h2 : u = v <;> simp [h1,h2,Prod.mk.injEq]
  · exact product_basis_index_card n A B

theorem tensor_copies_right_site_basis [Nonempty I] [Nonempty U] [Nonempty V]
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (n : ℕ)
    (A : Module.Basis U ℂ (Sq J)) (B : Module.Basis V ℂ (Sq (Fin n → J)))
    (hA : ∀ i j, tracePair ρ (localRight (I:=I) (A i)) (localRight (I:=I) (A j)) =
       if i = j then 1 else 0)
    (hB : ∀ i j, tracePair (tensorCopies ρ n)
        (localRight (I:=Fin n → I) (B i)) (localRight (I:=Fin n → I) (B j)) =
       if i = j then 1 else 0) :
    ∃ b : Module.Basis (U × V) ℂ (Sq (Fin (n+1) → J)),
      ∀ i, b i = localSiteProduct (A i.1) (B i.2) := by
  apply faithful_trace_basis_of_gram _ (tensorCopies_posDef hρ (n+1))
    faithful_right_linear localRight_injective
  · intro i j
    change tracePair (tensorCopies ρ (n+1))
        (localRight (I:=Fin (n+1) → I) (localSiteProduct (A i.1) (B i.2)))
        (localRight (I:=Fin (n+1) → I) (localSiteProduct (A j.1) (B j.2))) = _
    rw [tensor_copies_site_right_gram, hA, hB]
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    by_cases h1 : i = j <;> by_cases h2 : u = v <;> simp [h1,h2,Prod.mk.injEq]
  · exact product_basis_index_card n A B
end
end Nightfall.GEv6.FullRank
