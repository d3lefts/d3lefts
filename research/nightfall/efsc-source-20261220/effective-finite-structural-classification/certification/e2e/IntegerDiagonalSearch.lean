import IntegerDiagonalExistence
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Nat.Find

namespace Nightfall.FiniteClassification
open Matrix

abbrev PairedInverse (α β : Type*) :=
  {f : (α → β) × (β → α) // (∀ a, f.2 (f.1 a) = a) ∧ ∀ b, f.1 (f.2 b) = b}

def PairedInverse.ofEquiv {α β : Type*} (e : α ≃ β) : PairedInverse α β :=
  ⟨(e,e.symm),e.symm_apply_apply,e.apply_symm_apply⟩

instance pairedInverseEncodable (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Encodable α] [Encodable β] :
    Encodable (PairedInverse α β) := by
  letI : DecidablePred (fun f : (α → β) × (β → α) =>
      (∀ a, f.2 (f.1 a) = a) ∧ ∀ b, f.1 (f.2 b) = b) := fun _ => inferInstance
  exact Subtype.encodable

instance matrixIntEncodable {α β : Type*} [Fintype α] [Fintype β] [Encodable α] [Encodable β] : Encodable (Matrix α β ℤ) := by
  change Encodable (α → β → ℤ)
  infer_instance

abbrev DiagonalData (m n : ℕ) :=
  Σ r : ℕ, Σ k : ℕ, Σ z : ℕ,
    (PairedInverse (Fin r ⊕ Fin z) (Fin m)) ×
    (PairedInverse (Fin r ⊕ Fin k) (Fin n)) ×
    (Fin r → ℕ) ×
    Matrix (Fin r ⊕ Fin z) (Fin r ⊕ Fin z) ℤ ×
    Matrix (Fin r ⊕ Fin z) (Fin r ⊕ Fin z) ℤ ×
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ ×
    Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ

instance diagonalDataEncodable (m n : ℕ) : Encodable (DiagonalData m n) :=
  @Sigma.encodable ℕ _ inferInstance (fun r =>
    @Sigma.encodable ℕ _ inferInstance (fun k =>
      @Sigma.encodable ℕ _ inferInstance (fun z => by
        infer_instance)))

def validDiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : DiagonalData m n → Prop
  | ⟨_,_,_,er,ec,d,U,Ui,V,Vi⟩ =>
      (∀ i, 0 < d i) ∧ Ui * U = 1 ∧ V * Vi = 1 ∧
      (U * Matrix.of (fun i j => A (er.val.1 i) (ec.val.1 j))) * V =
        Matrix.of (fun i j => match i,j with
          | Sum.inl i, Sum.inl j => if i = j then (d i : ℤ) else 0
          | _,_ => 0)

instance validDiagonalDecidable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    DecidablePred (validDiagonal A) := by
  rintro ⟨r,k,z,er,ec,d,U,Ui,V,Vi⟩
  dsimp only [validDiagonal]
  infer_instance

theorem validDiagonal_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ c, validDiagonal A c := by
  obtain ⟨r,k,z,er,ec,d,U,Ui,V,Vi,h⟩ := integer_matrix_diagonal_certificate A
  exact ⟨⟨r,k,z,PairedInverse.ofEquiv er,PairedInverse.ofEquiv ec,d,U,Ui,V,Vi⟩,h⟩

private def encodedPredicate {C : Type*} [Encodable C] (p : C → Prop) (i : ℕ) : Prop :=
  match Encodable.decode (α := C) i with
  | none => False
  | some c => p c

private instance encodedPredicateDecidable {C : Type*} [Encodable C]
    (p : C → Prop) [DecidablePred p] : DecidablePred (encodedPredicate p) := by
  intro i
  unfold encodedPredicate
  split <;> infer_instance

private theorem existsCode {C : Type*} [Encodable C] (p : C → Prop) (h : ∃ c, p c) :
    ∃ i, encodedPredicate p i := by
  obtain ⟨c,hc⟩ := h
  refine ⟨Encodable.encode c,?_⟩
  simp only [encodedPredicate, Encodable.encodek, hc]

private def decodeValid {C : Type*} (p : C → Prop) (x : Option C) :
    (match x with | none => False | some c => p c) → {c // p c} :=
  match x with
  | none => False.elim
  | some c => fun h => ⟨c,h⟩

private def searchEncodable {C : Type*} [Encodable C] (p : C → Prop) [DecidablePred p]
    (h : ∃ c, p c) : {c // p c} :=
  decodeValid p (Encodable.decode (Nat.find (existsCode p h))) (Nat.find_spec (existsCode p h))

/-- Total executable exhaustive producer, with termination by diagonal-basis existence. -/
def produceDiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    {c : DiagonalData m n // validDiagonal A c} :=
  @searchEncodable (DiagonalData m n) (diagonalDataEncodable m n)
    (validDiagonal A) (validDiagonalDecidable A) (validDiagonal_exists A)

#print axioms validDiagonal_exists
#print axioms produceDiagonal
end Nightfall.FiniteClassification
