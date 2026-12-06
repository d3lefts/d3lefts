import GEKeyBornCopies
import GEKeySiteGramCap

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J U V S T : Type*}
variable [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype S] [Fintype T]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]
variable [DecidableEq S] [DecidableEq T]

def operatorWords {D U : Type*} [Fintype D] [DecidableEq D]
    (A : U → Sq D) : (n : ℕ) → (Fin n → U) → Sq (Fin n → D)
  | 0, _ => 1
  | n+1, i => localSiteProduct (A (i 0)) (operatorWords A n (fun k => i k.succ))

theorem operator_words_unit {D U : Type*} [Fintype D] [DecidableEq D]
    (A : U → Sq D) (u : U) (h : A u = 1) (n : ℕ) :
    operatorWords A n (fun _ => u) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [operatorWords, h, ih, local_site_product_identity]

theorem operator_words_left_gram (ρ : Sq (I × J)) (ht : ρ.trace = 1)
    (A : U → Sq I)
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
      if i = j then 1 else 0) (n : ℕ) :
    ∀ i j : Fin n → U, tracePair (tensorCopies ρ n)
        (localLeft (J:=Fin n → J) (operatorWords A n i))
        (localLeft (J:=Fin n → J) (operatorWords A n j)) =
      if i = j then 1 else 0 := by
  induction n with
  | zero =>
    intro i j
    have e : i = j := Subsingleton.elim _ _
    simp [e, operatorWords, localLeft, tracePair, Matrix.one_kronecker_one,
      tensor_copies_trace_one ρ ht]
  | succ n ih =>
    intro i j
    simp only [operatorWords]
    rw [tensor_copies_site_left_gram, hA, ih]
    have h : i = j ↔ i 0 = j 0 ∧ (fun k : Fin n => i k.succ) = (fun k => j k.succ) := by
      exact (splitLocalEquiv U n).injective.eq_iff.symm.trans Prod.ext_iff
    by_cases h0 : i 0 = j 0 <;>
      by_cases hs : (fun k : Fin n => i k.succ) = (fun k => j k.succ) <;>
      simp [h,h0,hs]

theorem operator_words_right_gram (ρ : Sq (I × J)) (ht : ρ.trace = 1)
    (B : V → Sq J)
    (hB : ∀ i j, tracePair ρ (localRight (I:=I) (B i)) (localRight (I:=I) (B j)) =
      if i = j then 1 else 0) (n : ℕ) :
    ∀ i j : Fin n → V, tracePair (tensorCopies ρ n)
        (localRight (I:=Fin n → I) (operatorWords B n i))
        (localRight (I:=Fin n → I) (operatorWords B n j)) =
      if i = j then 1 else 0 := by
  induction n with
  | zero =>
    intro i j
    have e : i = j := Subsingleton.elim _ _
    simp [e, operatorWords, localRight, tracePair, Matrix.one_kronecker_one,
      tensor_copies_trace_one ρ ht]
  | succ n ih =>
    intro i j
    simp only [operatorWords]
    rw [tensor_copies_site_right_gram, hB, ih]
    have h : i = j ↔ i 0 = j 0 ∧ (fun k : Fin n => i k.succ) = (fun k => j k.succ) := by
      exact (splitLocalEquiv V n).injective.eq_iff.symm.trans Prod.ext_iff
    by_cases h0 : i 0 = j 0 <;>
      by_cases hs : (fun k : Fin n => i k.succ) = (fun k => j k.succ) <;>
      simp [h,h0,hs]

theorem word_basis_index_card (A : Module.Basis U ℂ (Sq I)) (n : ℕ) :
    Fintype.card (Fin n → U) = Module.finrank ℂ (Sq (Fin n → I)) := by
  rw [square_operator_finrank, Fintype.card_fun, Fintype.card_fun, ← Module.finrank_eq_card_basis A,
    square_operator_finrank, pow_right_comm]

theorem centered_gram_submatrix_equiv (M : Matrix U V ℂ)
    (e : S ≃ U) (f : T ≃ V) (j : V) (c : ℝ)
    (h : (centeredGramBound (constantCoordProjector j) c - M.conjTranspose * M).PosSemidef) :
    (centeredGramBound (constantCoordProjector (f.symm j)) c -
      (M.submatrix e f).conjTranspose * M.submatrix e f).PosSemidef := by
  have hp : (constantCoordProjector j : Matrix V V ℂ).submatrix f f =
      constantCoordProjector (f.symm j) := by
    rw [constantCoordProjector, Matrix.submatrix_diagonal_equiv, constantCoordProjector]
    congr 1
    funext k
    change (if f k = j then (1 : ℂ) else 0) = if k = f.symm j then 1 else 0
    have eq : f k = j ↔ k = f.symm j := f.apply_eq_iff_eq_symm_apply
    simp [eq]
  have hg : (M.submatrix e f).conjTranspose = M.conjTranspose.submatrix f e := rfl
  have hd := h.submatrix f
  change ((constantCoordProjector j : Matrix V V ℂ).submatrix f f +
    c • ((1 : Matrix V V ℂ).submatrix f f - (constantCoordProjector j).submatrix f f) -
    (M.conjTranspose * M).submatrix f f).PosSemidef at hd
  rw [Matrix.submatrix_one_equiv, hp] at hd
  unfold centeredGramBound
  rw [hg, Matrix.submatrix_mul_equiv _ _ f e f]
  exact hd

/-- The actual recursively constructed copies carry the same Gram cap,
with the constant coefficient picked out by the all-constant index. -/
theorem operator_words_gram_cap (ρ : Sq (I × J)) (ht : ρ.trace = 1)
    (A : U → Sq I) (B : V → Sq J) (j0 : V) (c : ℝ) (hc : 0 ≤ c) (h1 : c ≤ 1)
    (h0 : (centeredGramBound (constantCoordProjector j0) c -
      (operatorCross ρ A B).conjTranspose * operatorCross ρ A B).PosSemidef) (n : ℕ) :
    let C := operatorCross (tensorCopies ρ n) (operatorWords A n) (operatorWords B n)
    (centeredGramBound (constantCoordProjector (fun _ : Fin n => j0)) c -
      C.conjTranspose * C).PosSemidef := by
  dsimp only
  induction n with
  | zero =>
    have hp : constantCoordProjector (fun _ : Fin 0 => j0) =
        (1 : Sq (Fin 0 → V)) := by
      apply Matrix.ext
      intro i j
      have h : i = j := Subsingleton.elim _ _
      have hi : i = (fun _ => j0) := Subsingleton.elim _ _
      have hj : j = (fun _ => j0) := Subsingleton.elim _ _
      simp [constantCoordProjector, Matrix.diagonal_apply, Matrix.one_apply, h, hi, hj]
    let C := operatorCross (tensorCopies ρ 0) (operatorWords A 0) (operatorWords B 0)
    have hC (i j) : C i j = 1 := by
      simp [C, operatorCross, operatorWords, localLeft, localRight, tracePair,
        Matrix.one_kronecker_one, tensor_copies_trace_one ρ ht]
    have hCC : C.conjTranspose * C = (1 : Sq (Fin 0 → V)) := by
      haveI : Unique (Fin 0 → U) := inferInstance
      apply Matrix.ext
      intro i j
      have h : i = j := Subsingleton.elim _ _
      simp [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, hC, h]
    change (centeredGramBound (constantCoordProjector (fun _ : Fin 0 => j0)) c -
      C.conjTranspose * C).PosSemidef
    rw [hp, hCC]
    simpa [centeredGramBound] using (Matrix.PosSemidef.zero : (0 : Sq (Fin 0 → V)).PosSemidef)
  | succ n ih =>
    let e := splitLocalEquiv U n
    let f := splitLocalEquiv V n
    have h := site_cross_gram_cap ρ n A B (operatorWords A n) (operatorWords B n)
      j0 (fun _ => j0) c hc h1 h0 ih
    have hr := centered_gram_submatrix_equiv _ e f (j0, fun _ => j0) c h
    have eq : f.symm (j0, fun _ => j0) = (fun _ : Fin (n+1) => j0) := by
      apply f.injective
      exact f.apply_symm_apply _
    rw [eq] at hr
    exact hr
end
end Nightfall.GEv6.FullRank
