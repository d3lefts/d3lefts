import GEKeyTensorGram
import GEFaithfulCorrelationCompact
import GEFaithfulTensorCopies

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Separating the leading copy from the tail is a bijection, not just an
injection. This identifies all operator-space dimensions in the recursion. -/
def gramSplitSiteEquiv (n : ℕ) : Paired I J (n+1) ≃ (I × J) × Paired I J n where
  toFun := splitSite
  invFun p := (Fin.cases p.1.1 p.2.1, Fin.cases p.1.2 p.2.2)
  left_inv p := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [splitSite]
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [splitSite]
  right_inv p := by
    rcases p with ⟨⟨i,j⟩,⟨u,v⟩⟩
    simp [splitSite]

def localSiteProduct {D : Type*} {n : ℕ}
    (A : Sq D) (B : Sq (Fin n → D)) : Sq (Fin (n+1) → D) :=
  (A ⊗ₖ B).submatrix (fun x => (x 0, fun i => x i.succ))
    (fun x => (x 0, fun i => x i.succ))

theorem local_left_site_product {n : ℕ}
    (A : Sq I) (B : Sq (Fin n → I)) :
    localLeft (J := Fin (n+1) → J) (localSiteProduct A B) =
      Matrix.reindex ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm)
        ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm)
        ((localLeft (J:=J) A) ⊗ₖ (localLeft (J:=Fin n → J) B)) := by
  ext x y
  have h (u v : Fin (n+1) → J) :
      u = v ↔ u 0 = v 0 ∧ (fun t : Fin n => u t.succ) = (fun t => v t.succ) := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩
      funext k
      exact Fin.cases a (fun t => congrFun b t) k
  simp only [localLeft, localSiteProduct, Matrix.reindex_apply, Equiv.symm_symm,
    gramSplitSiteEquiv, Equiv.coe_fn_mk, splitSite, Matrix.submatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  change (A (x.1 0) (y.1 0) * B (fun i => x.1 i.succ) (fun i => y.1 i.succ)) *
      ((1 : Sq (Fin (n+1) → J)) x.2 y.2) = _
  rw [Matrix.one_apply]
  by_cases he : x.2 = y.2
  · obtain ⟨h0, hs⟩ := (h x.2 y.2).mp he
    simp [he, h0, hs]
  · by_cases h0 : x.2 0 = y.2 0
    · have hs : (fun t : Fin n => x.2 t.succ) ≠ (fun t => y.2 t.succ) :=
        fun hs => he ((h x.2 y.2).mpr ⟨h0,hs⟩)
      simp [he, h0, hs]
    · simp [he, h0]

theorem local_right_site_product {n : ℕ}
    (A : Sq J) (B : Sq (Fin n → J)) :
    localRight (I := Fin (n+1) → I) (localSiteProduct A B) =
      Matrix.reindex ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm)
        ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm)
        ((localRight (I:=I) A) ⊗ₖ (localRight (I:=Fin n → I) B)) := by
  ext x y
  have h (u v : Fin (n+1) → I) :
      u = v ↔ u 0 = v 0 ∧ (fun t : Fin n => u t.succ) = (fun t => v t.succ) := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩
      funext k
      exact Fin.cases a (fun t => congrFun b t) k
  simp only [localRight, localSiteProduct, Matrix.reindex_apply, Equiv.symm_symm,
    gramSplitSiteEquiv, Equiv.coe_fn_mk, splitSite, Matrix.submatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  change ((1 : Sq (Fin (n+1) → I)) x.1 y.1) *
      (A (x.2 0) (y.2 0) * B (fun i => x.2 i.succ) (fun i => y.2 i.succ)) = _
  rw [Matrix.one_apply]
  by_cases he : x.1 = y.1
  · obtain ⟨h0, hs⟩ := (h x.1 y.1).mp he
    simp [he, h0, hs]
  · by_cases h0 : x.1 0 = y.1 0
    · have hs : (fun t : Fin n => x.1 t.succ) ≠ (fun t => y.1 t.succ) :=
        fun hs => he ((h x.1 y.1).mpr ⟨h0,hs⟩)
      simp [he, h0, hs]
    · simp [he, h0]

theorem tensor_copies_succ_reindex (ρ : Sq (I × J)) (n : ℕ) :
    tensorCopies ρ (n+1) =
      Matrix.reindex ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm)
        ((gramSplitSiteEquiv (I:=I) (J:=J) n).symm) (ρ ⊗ₖ tensorCopies ρ n) := by
  rfl

/-- The actual trace cross-matrix of simple products is the Kronecker
product of the one-site and tail cross-matrices. -/
theorem tensor_copies_site_cross (ρ : Sq (I × J)) (n : ℕ)
    (A : Sq I) (X : Sq (Fin n → I)) (B : Sq J) (Y : Sq (Fin n → J)) :
    tracePair (tensorCopies ρ (n+1))
      (localLeft (J:=Fin (n+1) → J) (localSiteProduct A X))
      (localRight (I:=Fin (n+1) → I) (localSiteProduct B Y)) =
    tracePair ρ (localLeft (J:=J) A) (localRight (I:=I) B) *
      tracePair (tensorCopies ρ n)
        (localLeft (J:=Fin n → J) X) (localRight (I:=Fin n → I) Y) := by
  rw [tensor_copies_succ_reindex, local_left_site_product, local_right_site_product,
    matrix_trace_pair_reindex, trace_pair_kronecker]

theorem tensor_copies_site_left_gram (ρ : Sq (I × J)) (n : ℕ)
    (A B : Sq I) (X Y : Sq (Fin n → I)) :
    tracePair (tensorCopies ρ (n+1))
      (localLeft (J:=Fin (n+1) → J) (localSiteProduct A X))
      (localLeft (J:=Fin (n+1) → J) (localSiteProduct B Y)) =
    tracePair ρ (localLeft (J:=J) A) (localLeft (J:=J) B) *
      tracePair (tensorCopies ρ n)
        (localLeft (J:=Fin n → J) X) (localLeft (J:=Fin n → J) Y) := by
  rw [tensor_copies_succ_reindex, local_left_site_product, local_left_site_product,
    matrix_trace_pair_reindex, trace_pair_kronecker]

theorem tensor_copies_site_right_gram (ρ : Sq (I × J)) (n : ℕ)
    (A B : Sq J) (X Y : Sq (Fin n → J)) :
    tracePair (tensorCopies ρ (n+1))
      (localRight (I:=Fin (n+1) → I) (localSiteProduct A X))
      (localRight (I:=Fin (n+1) → I) (localSiteProduct B Y)) =
    tracePair ρ (localRight (I:=I) A) (localRight (I:=I) B) *
      tracePair (tensorCopies ρ n)
        (localRight (I:=Fin n → I) X) (localRight (I:=Fin n → I) Y) := by
  rw [tensor_copies_succ_reindex, local_right_site_product, local_right_site_product,
    matrix_trace_pair_reindex, trace_pair_kronecker]
end
end Nightfall.GEv6.FullRank
