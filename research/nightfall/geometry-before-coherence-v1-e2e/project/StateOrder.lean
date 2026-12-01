import QuantumMarginals

namespace Nightfall.GeometryBeforeCoherence
open Finset
open scoped BigOperators ComplexOrder Matrix

noncomputable def densityScale (n : ℕ) : ℝ :=
  ((Fintype.card (Word n) : ℝ)⁻¹)

theorem density_scale_pos (n : ℕ) : 0<densityScale n := by
  unfold densityScale
  rw [word_card]
  positivity

noncomputable def indicatorVector (n : ℕ) : Config n → ℂ := by
  classical
  exact fun x => if codeMember n x then 1 else 0

theorem canonical_outer (n : ℕ) :
    canonicalDensity n =
      densityScale n • Matrix.vecMulVec (indicatorVector n) (star (indicatorVector n)) := by
  classical
  ext x y
  by_cases hx : codeMember n x <;> by_cases hy : codeMember n y <;>
    simp [canonicalDensity,densityScale,indicatorVector,Matrix.vecMulVec,hx,hy,
      Complex.real_smul,Complex.ofReal_inv]

theorem canonical_psd (n : ℕ) : (canonicalDensity n).PosSemidef := by
  rw [canonical_outer]
  exact (Matrix.posSemidef_vecMulVec_self_star (indicatorVector n)).smul (density_scale_pos n).le

theorem canonical_trace (n : ℕ) : (∑ x, canonicalDensity n x x)=1 := by
  classical
  unfold canonicalDensity
  simp_rw [and_self]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,code_member_card,nsmul_eq_mul]
  apply mul_inv_cancel₀
  rw [word_card]
  positivity

theorem diagonal_psd (n : ℕ) : (diagonalDensity n).PosSemidef := by
  classical
  have h : diagonalDensity n = Matrix.diagonal (fun x => canonicalDensity n x x) := by
    ext x y
    by_cases he : x=y
    · subst y
      simp [diagonalDensity]
    · simp [diagonalDensity,Matrix.diagonal,he]
  rw [h]
  exact Matrix.PosSemidef.diagonal (fun x => (canonical_psd n).diag_nonneg)

theorem diagonal_trace (n : ℕ) : (∑ x, diagonalDensity n x x)=1 := by
  classical
  simpa [diagonalDensity] using canonical_trace n

theorem canonical_ne_dephased (n : ℕ) : canonicalDensity n≠diagonalDensity n := by
  classical
  let a := zero n
  let b := basisWord n
  have hab : a≠b := by
    intro h
    have he := congrArg (weight n) h
    change weight n (zero n)=weight n (basisWord n) at he
    rw [weight_zero,basis_weight] at he
    have hh : 0<2^n := by positivity
    omega
  have hx : eval n a≠eval n b := fun h => hab (eval_injective n h)
  intro h
  have he := congrFun (congrFun h (eval n a)) (eval n b)
  have ha : codeMember n (eval n a) := ⟨a,rfl⟩
  have hb : codeMember n (eval n b) := ⟨b,rfl⟩
  simp [canonicalDensity,diagonalDensity,ha,hb,hx] at he
  have hn : (Fintype.card (Word n):ℂ)≠0 := by rw [word_card]; positivity
  exact hn he

def DeterminesState (n k : ℕ) : Prop :=
  ∀ M : Matrix (Config n) (Config n) ℂ,
    M.PosSemidef → (∑ x,M x x)=1 →
    SameMarginals n k M (canonicalDensity n) → M=canonicalDensity n

/-- Full sharp marginal order in the finite density-matrix model. -/
theorem sharp_state_order (n : ℕ) (hn : 2≤n) :
    DeterminesState n (2^n) ∧ ∀ k<2^n, ¬ DeterminesState n k := by
  constructor
  · intro M hM htrace hm
    exact state_determination_upper n hn M hM htrace hm
  · intro k hk h
    have hm : SameMarginals n k (diagonalDensity n) (canonicalDensity n) := by
      intro S hS
      exact (state_marginal_lower n k hk S hS).symm
    exact canonical_ne_dephased n
      (h (diagonalDensity n) (diagonal_psd n) (diagonal_trace n) hm).symm

-- The placed density tensors use exactly the matrix entries already used
-- for marginal determination, regrouped into local matrix-unit pairs.
def matrixAsTensor (n : ℕ) (M : Matrix (Config n) (Config n) ℂ) :
    Coeff (Site n) (ZMod 2 × ZMod 2) :=
  fun y => M (fun i => (y i).1) (fun i => (y i).2)

theorem actual_code_mem (n : ℕ) (x : Config n) :
    x∈actualCode n ↔ codeMember n x := by
  classical
  simp [actualCode,codeMember]

theorem actual_code_card (n : ℕ) : (actualCode n).card=Fintype.card (Word n) := by
  classical
  unfold actualCode
  rw [Finset.card_image_of_injective _ (eval_injective n),Finset.card_univ]

theorem coherent_tensor_bridge (n : ℕ) :
    matrixAsTensor n (canonicalDensity n)=coherentTensor (actualCode n) := by
  classical
  funext y
  unfold matrixAsTensor canonicalDensity coherentTensor siteProduct codeTensor
  rw [actual_code_card]
  simp_rw [actual_code_mem]
  by_cases h1 : codeMember n (fun i => (y i).1) <;>
    by_cases h2 : codeMember n (fun i => (y i).2) <;> simp [h1,h2]

theorem dephased_tensor_bridge (n : ℕ) :
    matrixAsTensor n (diagonalDensity n)=dephasedTensor (actualCode n) := by
  classical
  funext y
  unfold matrixAsTensor diagonalDensity canonicalDensity dephasedTensor diagEmbed codeTensor
  rw [actual_code_card]
  simp_rw [actual_code_mem]
  by_cases he : ∀ i, (y i).1=(y i).2
  · have h : (fun i => (y i).1)=(fun i => (y i).2) := funext he
    simp [he,h]
  · have h : (fun i => (y i).1)≠(fun i => (y i).2) :=
      fun hh => he (congrFun hh)
    simp [he,h]

theorem same_geometry_density_price (n : ℕ) (H : PlacedPrice (Site n)) :
    H.H (ZMod 2 × ZMod 2) (matrixAsTensor n (canonicalDensity n)) =
      2*H.H (ZMod 2 × ZMod 2) (matrixAsTensor n (diagonalDensity n)) := by
  rw [coherent_tensor_bridge,dephased_tensor_bridge]
  exact tensor_code_price_gap n H

end Nightfall.GeometryBeforeCoherence
