import DRTrace

/-! # Section 10: proofs -/

open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

variable {l m n κ : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype κ] [DecidableEq l]
  [DecidableEq m] [DecidableEq n]

theorem kraus_vecMulVec (A B : Matrix m n ℂ) (u v : n → ℂ) :
    A * Matrix.vecMulVec u (star v) * Bᴴ = Matrix.vecMulVec (A *ᵥ u) (star (B *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem trace_mul_vecMulVec (W : Matrix n n ℂ) (u v : n → ℂ) :
    (W * Matrix.vecMulVec u (star v)).trace = star v ⬝ᵥ (W *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

section Instrument
variable {E 𝒜 : Type} [Fintype E] [DecidableEq E] [Fintype 𝒜]

/-- The Kraus operators `|e⟩ ⊗ K_{e,α}` of the flagged channel. -/
def flagK (K : E → 𝒜 → Matrix m n ℂ) (a : E × 𝒜) : Matrix (m × E) n ℂ :=
  Matrix.of fun i j => if i.2 = a.1 then K a.1 a.2 i.1 j else 0

theorem flagOut_eq (K : E → 𝒜 → Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    flagOut K ρ = krausMap (flagK K) ρ := by
  ext ⟨i, e⟩ ⟨j, e'⟩
  have hterm : ∀ a : E × 𝒜, (flagK K a * ρ * (flagK K a)ᴴ) (i, e) (j, e') =
      if e = a.1 ∧ e' = a.1 then (K a.1 a.2 * ρ * (K a.1 a.2)ᴴ) i j else 0 := by
    intro a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagK, Matrix.of_apply]
    by_cases h1 : e = a.1 <;> by_cases h2 : e' = a.1 <;> simp [h1, h2]
  rw [flagOut, Matrix.blockDiagonal_apply]
  simp only [krausMap, Matrix.sum_apply, hterm, Fintype.sum_prod_type]
  by_cases h : e = e'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun α _ => ?_
    rw [if_neg]
    rintro ⟨rfl, h2⟩
    exact h h2.symm

theorem flagK_mul (K : E → 𝒜 → Matrix m n ℂ) (a b : E × 𝒜) :
    (flagK K a)ᴴ * flagK K b = if a.1 = b.1 then (K a.1 a.2)ᴴ * K b.1 b.2 else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagK, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single a.1 (by
    intro e _ he; simp [he]) (by simp)]
  by_cases h : a.1 = b.1
  · simp [h, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · simp [h]

theorem flagK_complete {K : E → 𝒜 → Matrix m n ℂ} (hK : InstrComplete K) :
    Complete (flagK K) := by
  unfold Complete
  simp only [flagK_mul, if_true, Fintype.sum_prod_type]
  exact hK

theorem recLaw_eq (K : E → 𝒜 → Matrix m n ℂ) (v : n → ℂ) (e : E) :
    recLaw K v e = ∑ α, nrm (K e α *ᵥ v) ^ 2 := by
  unfold recLaw krausMap ketbra
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [kraus_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, dot_self, Complex.ofReal_re]

theorem recLaw_nonneg (K : E → 𝒜 → Matrix m n ℂ) (v : n → ℂ) (e : E) : 0 ≤ recLaw K v e := by
  rw [recLaw_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem recLaw_sum {K : E → 𝒜 → Matrix m n ℂ} (hK : InstrComplete K) {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) : ∑ e, recLaw K v e = 1 := by
  have h1 := sum_nrm_kraus (K := fun a : E × 𝒜 => K a.1 a.2)
    (by unfold Complete; rw [Fintype.sum_prod_type]; exact hK) v
  rw [Fintype.sum_prod_type] at h1
  simp only [recLaw_eq]
  rw [h1]
  rw [dot_self] at hv
  exact_mod_cast hv

theorem nrm_flagK (K : E → 𝒜 → Matrix m n ℂ) (a : E × 𝒜) (x : n → ℂ) :
    nrm (flagK K a *ᵥ x) = nrm (K a.1 a.2 *ᵥ x) := by
  have : ((nrm (flagK K a *ᵥ x) ^ 2 : ℝ) : ℂ) = ((nrm (K a.1 a.2 *ᵥ x) ^ 2 : ℝ) : ℂ) := by
    rw [nrm_mulVec_sq, nrm_mulVec_sq, flagK_mul, if_pos rfl]
  have h : nrm (flagK K a *ᵥ x) ^ 2 = nrm (K a.1 a.2 *ᵥ x) ^ 2 := by exact_mod_cast this
  exact (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 h

theorem ketbra_diff (v w : n → ℂ) : ketbra (phaseKet 1 v w) - ketbra (phaseKet (-1) v w) =
    Matrix.vecMulVec v (star w) + Matrix.vecMulVec w (star v) := by
  have h2 : (((√2 : ℝ) : ℂ))⁻¹ * (((√2 : ℝ) : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j
  simp only [ketbra, phaseKet, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul, star_mul', star_add, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, map_one, map_neg]
  linear_combination (2 * (v i * (starRingEnd ℂ) (w j) + w i * (starRingEnd ℂ) (v j))) * h2

theorem coherence_bound (K : E → 𝒜 → Matrix m n ℂ) (v w : n → ℂ) :
    tDist (flagOut K (ketbra (phaseKet 1 v w))) (flagOut K (ketbra (phaseKet (-1) v w))) ≤
      ∑ e, √(recLaw K v e * recLaw K w e) := by
  unfold tDist
  rw [flagOut_eq, flagOut_eq, ← krausMap_sub, ketbra_diff]
  obtain ⟨W, hW, h⟩ := exists_contr
    (krausMap (flagK K) (Matrix.vecMulVec v (star w) + Matrix.vecMulVec w (star v)))
  have h1 : ∀ a : E × 𝒜, ‖(W * (flagK K a * (Matrix.vecMulVec v (star w) +
      Matrix.vecMulVec w (star v)) * (flagK K a)ᴴ)).trace‖ ≤
      2 * (nrm (K a.1 a.2 *ᵥ v) * nrm (K a.1 a.2 *ᵥ w)) := by
    intro a
    rw [Matrix.mul_add, Matrix.add_mul, kraus_vecMulVec, kraus_vecMulVec, Matrix.mul_add,
      Matrix.trace_add, trace_mul_vecMulVec, trace_mul_vecMulVec]
    refine (norm_add_le _ _).trans ?_
    have b1 := (cs (flagK K a *ᵥ w) (W *ᵥ (flagK K a *ᵥ v))).trans
      (mul_le_mul_of_nonneg_left (hW _) (nrm_nonneg _))
    have b2 := (cs (flagK K a *ᵥ v) (W *ᵥ (flagK K a *ᵥ w))).trans
      (mul_le_mul_of_nonneg_left (hW _) (nrm_nonneg _))
    rw [nrm_flagK, nrm_flagK] at b1 b2
    linarith
  have h2 : traceNorm (krausMap (flagK K) (Matrix.vecMulVec v (star w) +
      Matrix.vecMulVec w (star v))) ≤ ∑ a : E × 𝒜, 2 * (nrm (K a.1 a.2 *ᵥ v) *
        nrm (K a.1 a.2 *ᵥ w)) := by
    have : traceNorm (krausMap (flagK K) (Matrix.vecMulVec v (star w) +
        Matrix.vecMulVec w (star v))) = ‖(W * krausMap (flagK K) (Matrix.vecMulVec v (star w) +
        Matrix.vecMulVec w (star v))).trace‖ := by
      rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
    rw [this, krausMap, Matrix.mul_sum, Matrix.trace_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => h1 a)
  rw [Fintype.sum_prod_type] at h2
  simp only [← Finset.mul_sum] at h2
  have h3 : ∀ e, ∑ α, nrm (K e α *ᵥ v) * nrm (K e α *ᵥ w) ≤ √(recLaw K v e * recLaw K w e) := by
    intro e
    rw [Real.sqrt_mul (recLaw_nonneg _ _ _), recLaw_eq, recLaw_eq]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have h4 := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => h3 e
  linarith

theorem bc_bound (p q : E → ℝ) (hp : ∀ e, 0 ≤ p e) (hq : ∀ e, 0 ≤ q e) (hp1 : ∑ e, p e = 1)
    (hq1 : ∑ e, q e = 1) : ∑ e, √(p e * q e) ≤ √(1 - ((∑ e, |p e - q e|) / 2) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  set B := ∑ e, √(p e * q e) with hB
  have e1 : ∑ e, |√(p e) - √(q e)| ^ 2 = 2 - 2 * B := by
    have : ∀ e, |√(p e) - √(q e)| ^ 2 = p e + q e - 2 * √(p e * q e) := by
      intro e
      rw [sq_abs, sub_sq, Real.sq_sqrt (hp e), Real.sq_sqrt (hq e), Real.sqrt_mul (hp e)]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    rw [← hB]; norm_num
  have e2 : ∑ e, (√(p e) + √(q e)) ^ 2 = 2 + 2 * B := by
    have : ∀ e, (√(p e) + √(q e)) ^ 2 = p e + q e + 2 * √(p e * q e) := by
      intro e
      rw [add_sq, Real.sq_sqrt (hp e), Real.sq_sqrt (hq e), Real.sqrt_mul (hp e)]; ring
    simp only [this, Finset.sum_add_distrib, hp1, hq1, ← Finset.mul_sum]
    rw [← hB]; norm_num
  have e3 : ∀ e, |p e - q e| = |√(p e) - √(q e)| * (√(p e) + √(q e)) := by
    intro e
    have h : p e - q e = (√(p e) - √(q e)) * (√(p e) + √(q e)) := by
      have h1 := Real.sq_sqrt (hp e)
      have h2 := Real.sq_sqrt (hq e)
      linear_combination -h1 + h2
    rw [h, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun e => |√(p e) - √(q e)|)
    fun e => √(p e) + √(q e)
  rw [e1, e2] at cs
  simp only [← e3] at cs
  nlinarith

theorem recTV_bound {K : E → 𝒜 → Matrix m n ℂ} (hK : InstrComplete K) {v w : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) :
    ∑ e, √(recLaw K v e * recLaw K w e) ≤ √(1 - recTV K v w ^ 2) :=
  bc_bound _ _ (recLaw_nonneg K v) (recLaw_nonneg K w) (recLaw_sum hK hv) (recLaw_sum hK hw)

end Instrument

/-- The swap `|0⟩⟨1| + |1⟩⟨0|` in each flag block. -/
def flagSwap : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℂ :=
  Matrix.of fun i j => if i.2 = j.2 ∧ i.1 ≠ j.1 then 1 else 0

theorem contr_flagSwap : Contr flagSwap := by
  intro x
  have h : flagSwap *ᵥ x = fun i => x (i.1 + 1, i.2) := by
    funext ⟨i, b⟩
    simp only [Matrix.mulVec, dotProduct, flagSwap, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fintype.sum_bool]
    fin_cases i <;> cases b <;> simp
  rw [h]
  unfold nrm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply le_of_eq
  congr 1
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  simp
  ring

/-- A real diagonal two-by-two operator. -/
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), 0; 0, (b : ℂ)]

theorem diag2_zero (a b : ℝ) : diag2 a b *ᵥ ![1, 0] = ![(a : ℂ), 0] := by
  funext i; fin_cases i <;> simp [diag2, Matrix.mulVec, dotProduct]

theorem diag2_one (a b : ℝ) : diag2 a b *ᵥ ![0, 1] = ![0, (b : ℂ)] := by
  funext i; fin_cases i <;> simp [diag2, Matrix.mulVec, dotProduct]

theorem diag2_law (a b : ℝ) : (diag2 a b * ketbra ![1, 0] * (diag2 a b)ᴴ).trace.re = a * a ∧
    (diag2 a b * ketbra ![0, 1] * (diag2 a b)ᴴ).trace.re = b * b := by
  unfold ketbra
  rw [kraus_vecMulVec, kraus_vecMulVec, diag2_zero, diag2_one, Matrix.trace_vecMulVec,
    Matrix.trace_vecMulVec]
  constructor <;> simp [dotProduct, Fin.sum_univ_two]

theorem diag2_sq (a b : ℝ) : (diag2 a b)ᴴ * diag2 a b = !![((a * a : ℝ) : ℂ), 0; 0, ((b * b : ℝ) : ℂ)] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem diag2_cross (a b : ℝ) : diag2 a b * (Matrix.vecMulVec ![1, 0] (star ![0, 1]) +
    Matrix.vecMulVec ![0, 1] (star ![1, 0])) * (diag2 a b)ᴴ =
      !![0, ((a * b : ℝ) : ℂ); ((a * b : ℝ) : ℂ), 0] := by
  rw [Matrix.mul_add, Matrix.add_mul, kraus_vecMulVec, kraus_vecMulVec, diag2_zero, diag2_one]
  ext i j
  rw [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The instrument that saturates both bounds. -/
noncomputable def satK (D : ℝ) (e : Bool) (_ : Unit) : Matrix (Fin 2) (Fin 2) ℂ :=
  if e then diag2 (√((1 + D) / 2)) (√((1 - D) / 2)) else diag2 (√((1 - D) / 2)) (√((1 + D) / 2))

theorem sat_facts {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    ((√((1 + D) / 2) : ℝ) : ℂ) * ((√((1 + D) / 2) : ℝ) : ℂ) = ((1 + D) / 2 : ℝ) ∧
    ((√((1 - D) / 2) : ℝ) : ℂ) * ((√((1 - D) / 2) : ℝ) : ℂ) = ((1 - D) / 2 : ℝ) ∧
    √((1 + D) / 2) * √((1 - D) / 2) = √(1 - D ^ 2) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  · rw [← Real.sqrt_mul (by linarith), show (1 + D) / 2 * ((1 - D) / 2) = (1 - D ^ 2) / 2 ^ 2 by
      ring, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by norm_num)]

theorem sat_law {D : ℝ} (h0 : 0 ≤ D) (h1 : D ≤ 1) :
    recLaw (satK D) ![1, 0] true = (1 + D) / 2 ∧ recLaw (satK D) ![1, 0] false = (1 - D) / 2 ∧
    recLaw (satK D) ![0, 1] true = (1 - D) / 2 ∧ recLaw (satK D) ![0, 1] false = (1 + D) / 2 := by
  have a1 : √((1 + D) / 2) * √((1 + D) / 2) = (1 + D) / 2 := Real.mul_self_sqrt (by linarith)
  have a2 : √((1 - D) / 2) * √((1 - D) / 2) = (1 - D) / 2 := Real.mul_self_sqrt (by linarith)
  have e : ∀ v b, recLaw (satK D) v b = (satK D b () * ketbra v * (satK D b ())ᴴ).trace.re := by
    intro v b; simp [recLaw, krausMap]
  have d1 := diag2_law (√((1 + D) / 2)) (√((1 - D) / 2))
  have d2 := diag2_law (√((1 - D) / 2)) (√((1 + D) / 2))
  rw [a1, a2] at d1 d2
  rw [e, e, e, e]
  exact ⟨d1.1, d2.1, d1.2, d2.2⟩

theorem proof_10_2 : claim_10_2 := by
  refine ⟨fun m n E 𝒜 _ _ _ _ _ _ _ K v w hK hvw =>
    ⟨coherence_bound K v w, recTV_bound hK hvw.1 hvw.2.1⟩, fun D h0 h1 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := sat_facts h0 h1
  obtain ⟨l1, l2, l3, l4⟩ := sat_law h0 h1
  have hK : InstrComplete (satK D) := by
    unfold InstrComplete
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton]
    have b1 : √((1 + D) / 2) * √((1 + D) / 2) = (1 + D) / 2 := Real.mul_self_sqrt (by linarith)
    have b2 : √((1 - D) / 2) * √((1 - D) / 2) = (1 - D) / 2 := Real.mul_self_sqrt (by linarith)
    simp only [satK, if_true, Bool.false_eq_true, if_false, diag2_sq, b1, b2]
    have e : ((((1 + D) / 2 : ℝ) : ℂ)) + (((1 - D) / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
    ext i j
    rw [Matrix.add_apply]
    fin_cases i <;> fin_cases j
    · simpa using e
    · simp
    · simp
    · simpa [add_comm] using e
  have ho : OrthoPair (![1, 0] : Fin 2 → ℂ) ![0, 1] := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_two]
  have hD : recTV (satK D) ![1, 0] ![0, 1] = D := by
    simp only [recTV, Fintype.sum_bool, l1, l2, l3, l4]
    rw [show (1 + D) / 2 - (1 - D) / 2 = D by ring, show (1 - D) / 2 - (1 + D) / 2 = -D by ring,
      abs_neg, abs_of_nonneg h0]; ring
  have hBC : ∑ e, √(recLaw (satK D) ![1, 0] e * recLaw (satK D) ![0, 1] e) = √(1 - D ^ 2) := by
    simp only [Fintype.sum_bool, l1, l2, l3, l4]
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith), mul_comm (√((1 - D) / 2)), f3]
    ring
  refine ⟨satK D, hK, ho, hD, le_antisymm (coherence_bound _ _ _) ?_, hBC⟩
  rw [hBC]
  unfold tDist
  have hge := re_trace_le (flagOut (satK D) (ketbra (phaseKet 1 ![1, 0] ![0, 1])) -
    flagOut (satK D) (ketbra (phaseKet (-1) ![1, 0] ![0, 1]))) contr_flagSwap
  have hval : (flagSwap * (flagOut (satK D) (ketbra (phaseKet 1 ![1, 0] ![0, 1])) -
      flagOut (satK D) (ketbra (phaseKet (-1) ![1, 0] ![0, 1])))).trace =
      ((2 * √(1 - D ^ 2) : ℝ) : ℂ) := by
    rw [flagOut_eq, flagOut_eq, ← krausMap_sub, ketbra_diff, ← flagOut_eq]
    have hentry : ∀ e, krausMap (satK D e) (Matrix.vecMulVec ![1, 0] (star ![0, 1]) +
        Matrix.vecMulVec ![0, 1] (star ![1, 0])) =
        !![0, ((√(1 - D ^ 2) / 2 : ℝ) : ℂ); ((√(1 - D ^ 2) / 2 : ℝ) : ℂ), 0] := by
      intro e
      have e1 : ∀ X, krausMap (satK D e) X = satK D e () * X * (satK D e ())ᴴ := by
        intro X; simp [krausMap]
      rw [e1]
      cases e
      · exact (diag2_cross _ _).trans (by rw [mul_comm, f3])
      · exact (diag2_cross _ _).trans (by rw [f3])
    simp only [flagOut, hentry]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fintype.sum_bool, flagSwap, Matrix.of_apply, Matrix.blockDiagonal_apply]
    simp
    ring
  rw [hval, Complex.ofReal_re] at hge
  linarith

theorem ortho_dist {v w : n → ℂ} (h : OrthoPair v w) :
    1 ≤ tDist (ketbra (phaseKet 1 v w)) (ketbra (phaseKet (-1) v w)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : star w ⬝ᵥ v = 0 := by
    have := congrArg star h3
    rwa [star_zero, Matrix.star_dotProduct, star_star, dotProduct_comm] at this
  unfold tDist
  rw [ketbra_diff]
  let S : Matrix n n ℂ := Matrix.vecMulVec v (star w) + Matrix.vecMulVec w (star v)
  have hS : ∀ x, S *ᵥ x = (star w ⬝ᵥ x) • v + (star v ⬝ᵥ x) • w := by
    intro x
    simp only [S, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
    ext i; simp [mul_comm]
  have hC : Contr S := by
    intro x
    set α := star v ⬝ᵥ x with hα
    set β := star w ⬝ᵥ x with hβ
    have hα' : star x ⬝ᵥ v = star α := by
      rw [hα, Matrix.star_dotProduct, dotProduct_comm]
      simp [dotProduct_comm]
    have hβ' : star x ⬝ᵥ w = star β := by
      rw [hβ, Matrix.star_dotProduct, dotProduct_comm]
      simp [dotProduct_comm]
    have e1 : ((nrm (S *ᵥ x) ^ 2 : ℝ) : ℂ) = star β * β + star α * α := by
      rw [← dot_self, hS]
      simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]
      ring
    have e2 : ((nrm (x - (α • v + β • w)) ^ 2 : ℝ) : ℂ) =
        ((nrm x ^ 2 : ℝ) : ℂ) - (star β * β + star α * α) := by
      rw [← dot_self, ← dot_self]
      simp only [star_sub, star_add, star_smul, sub_dotProduct, add_dotProduct, dotProduct_sub,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4, ← hα, ← hβ,
        hα', hβ']
      ring
    rw [← e1, ← Complex.ofReal_sub] at e2
    have e3 : nrm (x - (α • v + β • w)) ^ 2 = nrm x ^ 2 - nrm (S *ᵥ x) ^ 2 := by exact_mod_cast e2
    refine (sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_
    have := sq_nonneg (nrm (x - (α • v + β • w)))
    linarith
  have hge := re_trace_le S hC
  have hval : (S * S).trace = 2 := by
    show (S * (Matrix.vecMulVec v (star w) + Matrix.vecMulVec w (star v))).trace = 2
    rw [Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec, trace_mul_vecMulVec, hS, hS]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, h1, h2, h3, h4]
    norm_num
  rw [hval] at hge
  have : (2 : ℂ).re = 2 := by norm_num
  rw [this] at hge
  show 1 ≤ traceNorm S / 2
  linarith

theorem proof_10_3 : claim_10_3 := by
  rintro m n E 𝒜 _ _ _ _ _ _ _ K v w 𝒱 hK hvw ⟨r, R, hR, rfl⟩
  have h1 := ortho_dist hvw
  have h2 := (tDist_kraus hR (flagOut K (ketbra (phaseKet 1 v w)))
    (flagOut K (ketbra (phaseKet (-1) v w)))).trans
    ((coherence_bound K v w).trans (recTV_bound hK hvw.1 hvw.2.1))
  have h3 := tDist_triangle (ketbra (phaseKet 1 v w))
    (krausMap R (flagOut K (ketbra (phaseKet 1 v w)))) (ketbra (phaseKet (-1) v w))
  have h4 := tDist_triangle (krausMap R (flagOut K (ketbra (phaseKet 1 v w))))
    (krausMap R (flagOut K (ketbra (phaseKet (-1) v w)))) (ketbra (phaseKet (-1) v w))
  rw [tDist_symm (ketbra (phaseKet 1 v w))] at h3
  have h5 := le_max_left
    (tDist (krausMap R (flagOut K (ketbra (phaseKet 1 v w)))) (ketbra (phaseKet 1 v w)))
    (tDist (krausMap R (flagOut K (ketbra (phaseKet (-1) v w)))) (ketbra (phaseKet (-1) v w)))
  have h6 := le_max_right
    (tDist (krausMap R (flagOut K (ketbra (phaseKet 1 v w)))) (ketbra (phaseKet 1 v w)))
    (tDist (krausMap R (flagOut K (ketbra (phaseKet (-1) v w)))) (ketbra (phaseKet (-1) v w)))
  linarith

/-! ### Theorems 10.5 and 10.6 -/

theorem proof_10_5 : claim_10_5 := by
  intro A A' B κ _ _ _ _ _ _ _ K ρ hK
  ext b b'
  let X : Matrix A A ℂ := Matrix.of fun a a' => ρ (a, b) (a', b')
  have h : ∀ (k : κ) (a : A'), ((K k ⊗ₖ (1 : Matrix B B ℂ)) * ρ *
      (K k ⊗ₖ (1 : Matrix B B ℂ))ᴴ) (a, b) (a, b') = (K k * X * (K k)ᴴ) a a := by
    intro k a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Matrix.one_apply, X, Matrix.of_apply]
    simp
  have h2 : trA (krausMap (fun a => K a ⊗ₖ (1 : Matrix B B ℂ)) ρ) b b' =
      ((1 : Matrix A' A' ℂ) * krausMap K X).trace := by
    rw [Matrix.one_mul]
    simp only [trA, krausMap, Matrix.sum_apply, h, Matrix.trace, Matrix.diag_apply]
  rw [h2, trace_krausMap]
  simp only [Matrix.mul_one]
  rw [hK, Matrix.one_mul]
  rfl

section LinExt
variable {E : Type} [PartialOrder E]

theorem linExt_swap {l₁ l₂ : List E} {a b : E} (h : IsLinExt (l₁ ++ a :: b :: l₂))
    (hab : ¬ a ≤ b) : IsLinExt (l₁ ++ b :: a :: l₂) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun e => by have := h2 e; simp only [List.mem_append, List.mem_cons] at this ⊢; tauto⟩
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at h1 ⊢
  obtain ⟨p1, ⟨p2, p3, p4⟩, p5⟩ := h1
  refine ⟨p1, ⟨?_, ?_, p4⟩, ?_⟩
  · rintro x (rfl | hx)
    · exact hab
    · exact p3 x hx
  · intro x hx; exact p2 x (Or.inr hx)
  · rintro x hx y (rfl | rfl | hy)
    · exact p5 x hx _ (Or.inr (Or.inl rfl))
    · exact p5 x hx _ (Or.inl rfl)
    · exact p5 x hx y (Or.inr (Or.inr hy))

theorem linExt_independent {X : Type} (F : List E → X)
    (hF : ∀ (l₁ : List E) (a b : E) (l₂ : List E), IsLinExt (l₁ ++ a :: b :: l₂) → ¬ a ≤ b → ¬ b ≤ a →
      F (l₁ ++ a :: b :: l₂) = F (l₁ ++ b :: a :: l₂)) :
    ∀ (l' l p : List E), l.Perm l' → IsLinExt (p ++ l) → IsLinExt (p ++ l') →
      F (p ++ l) = F (p ++ l') := by
  intro l'
  induction l' with
  | nil => intro l p hp _ _; rw [hp.eq_nil]
  | cons e t ih =>
    intro l p hp hl hl'
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_cons_self (a := e)))
    -- everything before `e` is incomparable with it
    have hinc : ∀ y ∈ l₁, ¬ y ≤ e ∧ ¬ e ≤ y := by
      intro y hy
      have h1 := (List.pairwise_append.1 (List.pairwise_append.1 hl.1).2.1).2.2 y hy e
        (List.mem_cons_self)
      refine ⟨?_, h1⟩
      have hyt : y ∈ t := by
        have : y ∈ e :: t := hp.subset (List.mem_append_left _ hy)
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd le_rfl h1
        · exact h
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hl'.1).2.1).1 y hyt
    have move : ∀ (l₁ l₂ : List E), (∀ y ∈ l₁, ¬ y ≤ e ∧ ¬ e ≤ y) →
        IsLinExt (p ++ (l₁ ++ e :: l₂)) →
        F (p ++ (l₁ ++ e :: l₂)) = F (p ++ e :: (l₁ ++ l₂)) ∧
          IsLinExt (p ++ e :: (l₁ ++ l₂)) := by
      intro l₁
      induction l₁ using List.reverseRecOn with
      | nil => intro l₂ _ h; exact ⟨rfl, h⟩
      | append_singleton l₁ y ihl =>
        intro l₂ hy h
        have e1 : p ++ ((l₁ ++ [y]) ++ e :: l₂) = (p ++ l₁) ++ y :: e :: l₂ := by simp
        have e2 : p ++ (l₁ ++ e :: (y :: l₂)) = (p ++ l₁) ++ e :: y :: l₂ := by simp
        have hy' := hy y (by simp)
        rw [e1] at h ⊢
        have h' := linExt_swap h hy'.1
        rw [hF _ _ _ _ h hy'.1 hy'.2]
        rw [← e2] at h' ⊢
        have := ihl (y :: l₂) (fun z hz => hy z (by simp [hz])) h'
        simpa using this
    obtain ⟨m1, m2⟩ := move l₁ l₂ hinc hl
    have hp' : (l₁ ++ l₂).Perm t :=
      List.Perm.cons_inv (List.perm_middle.symm.trans hp)
    have := ih (l₁ ++ l₂) (p ++ [e]) hp' (by simpa using m2) (by simpa using hl')
    rw [m1]
    simpa using this

theorem linExt_perm {l l' : List E} (h : IsLinExt l) (h' : IsLinExt l') : l.Perm l' := by
  have nd : ∀ {l : List E}, IsLinExt l → l.Nodup := fun {l} hl =>
    hl.1.imp fun {a b} hab heq => hab heq.ge
  exact (List.perm_ext_iff_of_nodup (nd h) (nd h')).2 fun e => ⟨fun _ => h'.2 e, fun _ => h.2 e⟩

end LinExt

theorem proof_10_6 : claim_10_6 := by
  intro E Cond Inst _ cond inst H l l' hl hl'
  have := linExt_independent (fun l => (cond l, inst l))
    (fun l₁ a b l₂ h h1 h2 => Prod.ext (H l₁ a b l₂ h h1 h2).1 (H l₁ a b l₂ h h1 h2).2)
    l' l [] (linExt_perm hl hl') hl hl'
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end Nightfall.Realization
