"""Diagnostic-only proof-script compatibility patch for QICLean 36d856e.
Upstream Apache-2.0. No statement changes, no compiler/axiom changes.
The RC2 elaborator resolves several unqualified matrix lemmas as Pi lemmas.
Each replacement is checked against the immutable upstream text.
"""
from pathlib import Path
import sys

root = Path(sys.argv[1])
patches = {
    "Algebra/Matrix/MatrixAux.lean": [
        ("simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]",
         "simp only [trace, diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]"),
        ("    rw [mul_apply]\n    simp [diagonal_apply]\n  rw [hentry]",
         "    rw [Matrix.mul_apply]\n    simp [Matrix.diagonal_apply]\n  rw [hentry]"),
    ],
    "Algebra/Unitary/MatrixUnitaryBetween.lean": [
        ("simp [basisInclusion, mul_apply, one_apply, e.injective.eq_iff]",
         "simp [basisInclusion, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]"),
        ("simp [basisInclusion, mul_apply, one_apply]",
         "simp [basisInclusion, Matrix.mul_apply, Matrix.one_apply]"),
        ("rw [mul_apply, Finset.sum_eq_single a",
         "rw [Matrix.mul_apply, Finset.sum_eq_single a"),
        ("simp [basisInclusion, one_apply]", "simp [basisInclusion, Matrix.one_apply]"),
        ("simp only [basisInclusion, submatrix_apply, id, one_apply]",
         "simp only [basisInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply]"),
    ],
    "Algebra/Matrix/MatrixReindex.lean": [
        ("simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, mul_apply, conjTranspose_apply]",
         "simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply, Matrix.conjTranspose_apply]"),
    ],
    "Algebra/Matrix/MatrixTracePairing.lean": [
        ("diag, mul_apply, vecMulVec_apply, Pi.star_apply]", "diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]"),
        ("simp [trace, mul_apply, single_apply, ite_and, Finset.sum_ite_eq]", "simp [trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]"),
    ],
    "Entropy/Relative/EffectRelativeEntropy.lean": [
        ("simp only [mul_apply, conjTranspose_apply, twoOutcomeIsometry", "simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twoOutcomeIsometry"),
        ("simp [mul_apply, conjTranspose_apply, twoOutcomeIsometry", "simp [Matrix.mul_apply, Matrix.conjTranspose_apply, twoOutcomeIsometry"),
    ],
    "Algebra/PartialTrace.lean": [
        ("simp [hBA, one_apply]", "simp [hBA, Matrix.one_apply]"),
        ("partialTraceRight_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,\n    one_apply,", "partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,\n    Matrix.one_apply,"),
        ("partialTraceLeft_apply, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,\n    one_apply,", "partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,\n    Matrix.one_apply,"),
        ("simp only [mul_apply, Finset.mul_sum]", "simp only [Matrix.mul_apply, Finset.mul_sum]"),
    ],
    "Analysis/Convexity/LiebOperatorIntegral.lean": [
        ("simp only [add_apply, smul_apply, diagonal_apply_eq, Complex.real_smul]", "simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul]"),
        ("simp [add_apply, smul_apply, diagonal_apply_ne _ hij]", "simp [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]"),
    ],
    "Channel/Twirl/WeylTwirl.lean": [
        ("Complex.ofReal_sqrt_sq _ (Nat.cast_nonneg d), one_apply, Complex.ofReal_natCast", "Complex.ofReal_sqrt_sq _ (Nat.cast_nonneg d), Matrix.one_apply, Complex.ofReal_natCast"),
        ("rw [Matrix.sum_apply, Matrix.smul_apply, one_apply, smul_eq_mul]",
         "rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]"),
        ("simp only [mul_apply, star_apply, weylFourier, of_apply, star_div₀, Complex.star_def,",
         "simp only [Matrix.mul_apply, Matrix.star_apply, weylFourier, Matrix.of_apply, star_div₀, Complex.star_def,"),
    ],
}
for name, edits in patches.items():
    path = root / name
    data = path.read_text()
    for old, new in edits:
        count = data.count(old)
        if not count:
            raise RuntimeError(f"{name}: missing pinned proof fragment: {old}")
        print(f"{name}: {count} checked replacement(s)")
        data = data.replace(old, new)
    path.write_text(data)
