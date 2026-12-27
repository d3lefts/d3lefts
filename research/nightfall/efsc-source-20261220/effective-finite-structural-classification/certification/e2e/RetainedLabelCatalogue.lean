import PresentedBinomial

open scoped BigOperators Matrix
open Module
namespace Nightfall.FiniteClassification
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
  [DecidableEq K]

def labelExponentMatrix {m n : ℕ} (α : Fin m → Fin n → ℕ) (rep : Fin m → Fin m) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of (fun i j => (α i j : ℤ) - (α (rep i) j : ℤ))

def unitMonomial {m n : ℕ} (α : Fin m → Fin n → ℕ) (x : Fin n → Kˣ) (i : Fin m) : Kˣ :=
  ∏ j : Fin n, x j ^ α i j

theorem labelExponentMatrix_apply {m n : ℕ} (α : Fin m → Fin n → ℕ)
    (rep : Fin m → Fin m) (x : Fin n → Kˣ) (i : Fin m) :
    unitLaurent (labelExponentMatrix α rep) x i =
      unitMonomial α x i / unitMonomial α x (rep i) := by
  unfold unitLaurent labelExponentMatrix unitMonomial
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Matrix.of_apply, zpow_sub, zpow_natCast, div_eq_mul_inv]

def unionLabelCatalogue {m n : ℕ} {L : Type*} [DecidableEq L]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ) (α : Fin m → Fin n → ℕ)
    (labels : Finset L) (rep : L → Fin m → Fin m) (η : L → Fin m → Kˣ) :
    Finset (LaurentPiece K n) :=
  labels.biUnion (fun l => presentedBinomialCatalogue pb c (labelExponentMatrix α (rep l)) (η l))

private theorem finiteUnionCatalogue_iff {X P L : Type*} [DecidableEq P]
    (S : Finset L) (C : L → Finset P) (holds : L → X → Prop) (memP : P → X → Prop)
    (hC : ∀ l ∈ S, ∀ x, holds l x ↔ ∃ p ∈ C l, memP p x) (x : X) :
    (∃ l ∈ S, holds l x) ↔ ∃ p ∈ S.biUnion C, memP p x := by
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨p,hp,hx⟩ := (hC l hl x).mp h
    exact ⟨p,Finset.mem_biUnion.mpr ⟨l,hl,hp⟩,hx⟩
  · rintro ⟨p,hp,hx⟩
    obtain ⟨l,hl,hpl⟩ := Finset.mem_biUnion.mp hp
    exact ⟨l,hl,(hC l hl x).mpr ⟨p,hpl,hx⟩⟩

set_option maxHeartbeats 1000000 in
theorem unionLabelCatalogue_exact {m n : ℕ} {L : Type*} [DecidableEq L]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hθ : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K)*pb.gen^i.val = 0)
    (α : Fin m → Fin n → ℕ)
    (labels : Finset L) (rep : L → Fin m → Fin m) (η : L → Fin m → Kˣ)
    (hη : ∀ l ∈ labels, ∀ i, IsOfFinOrder (η l i)) (x : Fin n → Kˣ) :
    (∃ l ∈ labels, ∀ i, unitMonomial α x i = unitMonomial α x (rep l i) * η l i) ↔
      ∃ p ∈ unionLabelCatalogue pb c α labels rep η, (fun i => (x i : K)) ∈ p.points := by
  unfold unionLabelCatalogue
  refine finiteUnionCatalogue_iff labels (fun l => presentedBinomialCatalogue pb c (labelExponentMatrix α (rep l)) (η l))
    (fun l x => ∀ i, unitMonomial α x i = unitMonomial α x (rep l i) * η l i)
    (fun (p : LaurentPiece K n) (x : Fin n → Kˣ) => (fun i => (x i : K)) ∈ p.points) ?_ x
  intro l hl v
  have he : unitLaurent (labelExponentMatrix α (rep l)) v = η l ↔
      ∀ i, unitMonomial α v i = unitMonomial α v (rep l i) * η l i := by
    rw [funext_iff]
    simp only [labelExponentMatrix_apply, div_eq_iff_eq_mul']
  exact he.symm.trans (presentedBinomialCatalogue_exact pb c hθ
    (labelExponentMatrix α (rep l)) (η l) (hη l hl) v)

#print axioms unionLabelCatalogue_exact
end Nightfall.FiniteClassification
