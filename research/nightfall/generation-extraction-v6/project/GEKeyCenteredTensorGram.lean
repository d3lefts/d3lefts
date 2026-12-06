import GEKeyTensorGram

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- Squared norm bound with a single constant block and contraction on its complement. -/
def centeredGramBound (P : Matrix J J ℂ) (c : ℝ) : Matrix J J ℂ :=
  P + c • (1 - P)

theorem centered_gram_bound_product_gap (P : Matrix J J ℂ) (Q : Matrix L L ℂ)
    (c : ℝ) :
    centeredGramBound (P ⊗ₖ Q) c -
      centeredGramBound P c ⊗ₖ centeredGramBound Q c =
      (c * (1-c)) • ((1-P) ⊗ₖ (1-Q)) := by
  simp only [centeredGramBound, Matrix.add_kronecker, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, kronecker_sub_left_square,
    kronecker_sub_right_square, Matrix.one_kronecker_one, smul_sub, smul_add, smul_smul]
  module

/-- The same squared contraction cap survives a tensor product on the
complement of the tensor product of the two constant directions. -/
theorem centered_kronecker_gram_bound
    (A : Matrix I J ℂ) (B : Matrix K L ℂ)
    (P : Matrix J J ℂ) (Q : Matrix L L ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h1 : c ≤ 1)
    (hP : (1-P).PosSemidef) (hQ : (1-Q).PosSemidef)
    (hA : (centeredGramBound P c - A.conjTranspose * A).PosSemidef)
    (hB : (centeredGramBound Q c - B.conjTranspose * B).PosSemidef) :
    (centeredGramBound (P ⊗ₖ Q) c -
      (A ⊗ₖ B).conjTranspose * (A ⊗ₖ B)).PosSemidef := by
  have ha : (A.conjTranspose * A).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self A
  have hb : (B.conjTranspose * B).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self B
  have hb' : (centeredGramBound Q c).PosSemidef := by
    simpa [sub_add_cancel] using hB.add hb
  have hT : (centeredGramBound P c ⊗ₖ centeredGramBound Q c -
      (A ⊗ₖ B).conjTranspose * (A ⊗ₖ B)).PosSemidef := by
    have h := (hA.kronecker hb').add (ha.kronecker hB)
    rw [kronecker_sub_left_square, kronecker_sub_right_square] at h
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    convert h using 1 <;> abel
  have hgap : (centeredGramBound (P ⊗ₖ Q) c -
      centeredGramBound P c ⊗ₖ centeredGramBound Q c).PosSemidef := by
    rw [centered_gram_bound_product_gap]
    exact (hP.kronecker hQ).smul (mul_nonneg hc (sub_nonneg.mpr h1))
  convert hgap.add hT using 1 <;> abel
end
end Nightfall.GEv6.FullRank
