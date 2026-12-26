import DRS10

/-! # The trace norm by duality, and contractivity under Kraus maps -/

open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

variable {l m n κ : Type} [Fintype l] [Fintype m] [Fintype n] [Fintype κ]

/-- The Euclidean norm of a coordinate vector. -/
noncomputable def nrm (x : n → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖

theorem nrm_nonneg (x : n → ℂ) : 0 ≤ nrm x := norm_nonneg _

theorem inner_toLp (x y : n → ℂ) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ n) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]; rfl

theorem dot_self (x : n → ℂ) : star x ⬝ᵥ x = ((nrm x ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toLp, inner_self_eq_norm_sq_to_K, nrm]; norm_cast

theorem cs (x y : n → ℂ) : ‖star x ⬝ᵥ y‖ ≤ nrm x * nrm y := by
  rw [← inner_toLp]; exact norm_inner_le_norm _ _

theorem adj (A : Matrix m n ℂ) (x : n → ℂ) (y : m → ℂ) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem nrm_mulVec_sq (A : Matrix m n ℂ) (x : n → ℂ) :
    ((nrm (A *ᵥ x) ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by
  rw [← dot_self, adj, Matrix.mulVec_mulVec]

/-- Contractions. -/
def Contr (W : Matrix m n ℂ) : Prop := ∀ x, nrm (W *ᵥ x) ≤ nrm x

theorem contr_of_adj {W : Matrix m n ℂ} (h : Contr Wᴴ) : Contr W := by
  intro x
  have h1 : nrm (W *ᵥ x) ^ 2 ≤ nrm x * nrm (W *ᵥ x) := by
    have h2 : ((nrm (W *ᵥ x) ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ x)) := by
      rw [← dot_self, adj]
    have h3 : nrm (W *ᵥ x) ^ 2 = ‖star x ⬝ᵥ (Wᴴ *ᵥ (W *ᵥ x))‖ := by
      rw [← h2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h3]
    exact (cs _ _).trans (mul_le_mul_of_nonneg_left (h _) (nrm_nonneg _))
  rcases (nrm_nonneg (W *ᵥ x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact nrm_nonneg _
  · nlinarith

theorem entry_eq (U : Matrix n l ℂ) (M : Matrix n m ℂ) (V : Matrix m κ ℂ) (i : l) (j : κ) :
    (Uᴴ * M * V) i j = star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => V k j) := by
  rw [Matrix.mul_assoc]; rfl

variable [DecidableEq l] [DecidableEq m] [DecidableEq n]

theorem svd_data (A : Matrix m n ℂ) : ∃ (U : Matrix n n ℂ) (μ : n → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ i, 0 ≤ μ i) ∧ Uᴴ * (Aᴴ * A) * U = Matrix.diagonal (fun i => (μ i : ℂ)) ∧
      traceNorm A = ∑ i, √(μ i) := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hs : Aᴴ * A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨U, hH.eigenvalues, h1, h2,
    fun i => (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i, ?_, rfl⟩
  refine (congrArg (fun M => Uᴴ * M * U) hs).trans ?_
  calc Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U
      = (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]

theorem trace_conj {U : Matrix n n ℂ} (h : U * Uᴴ = 1) (M : Matrix n n ℂ) :
    (Uᴴ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Upper half of the duality. -/
theorem norm_trace_le (A : Matrix m n ℂ) {W : Matrix n m ℂ} (hW : Contr W) :
    ‖(W * A).trace‖ ≤ traceNorm A := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := svd_data A
  rw [h5, ← trace_conj h2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu : nrm (fun k => U k i) = 1 := by
    have h := entry_eq U (1 : Matrix n n ℂ) U i i
    rw [Matrix.mul_one, h1, Matrix.one_mulVec, dot_self, Matrix.one_apply_eq] at h
    have h' : nrm (fun k => U k i) ^ 2 = 1 := by exact_mod_cast h.symm
    exact (pow_eq_one_iff_of_nonneg (nrm_nonneg _) two_ne_zero).1 h'
  have hA : nrm (A *ᵥ fun k => U k i) = √(μ i) := by
    have h := entry_eq U (Aᴴ * A) U i i
    rw [h4, ← nrm_mulVec_sq, Matrix.diagonal_apply_eq] at h
    have h' : μ i = nrm (A *ᵥ fun k => U k i) ^ 2 := by exact_mod_cast h
    rw [h', Real.sqrt_sq (nrm_nonneg _)]
  show ‖(Uᴴ * (W * A) * U) i i‖ ≤ _
  rw [entry_eq, ← Matrix.mulVec_mulVec]
  refine (cs _ _).trans ?_
  rw [hu, one_mul, ← hA]
  exact hW _

/-- Lower half of the duality: the trace norm is attained at a contraction. -/
theorem exists_contr (A : Matrix m n ℂ) : ∃ W : Matrix n m ℂ, Contr W ∧
    (W * A).trace = (traceNorm A : ℂ) := by
  obtain ⟨U, μ, h1, h2, h3, h4, h5⟩ := svd_data A
  let g : Matrix n n ℂ := Matrix.diagonal fun i => (((√(μ i))⁻¹ : ℝ) : ℂ)
  have hg : gᴴ = g := by
    simp only [g, Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp
  refine ⟨U * g * Uᴴ * Aᴴ, contr_of_adj ?_, ?_⟩
  · intro y
    have hW : (U * g * Uᴴ * Aᴴ)ᴴ = A * (U * g * Uᴴ) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hg,
        Matrix.mul_assoc]
    have h6 : ((A * (U * g * Uᴴ))ᴴ * (A * (U * g * Uᴴ))) =
        (Uᴴ)ᴴ * (Matrix.diagonal fun i => if μ i = 0 then (0 : ℂ) else 1) * Uᴴ := by
      have e : ((A * (U * g * Uᴴ))ᴴ * (A * (U * g * Uᴴ))) =
          U * (g * (Uᴴ * (Aᴴ * A) * U) * g) * Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hg,
          Matrix.mul_assoc]
      rw [e, h4, Matrix.conjTranspose_conjTranspose]
      congr 2
      simp only [g, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      split_ifs with h
      · rw [h]; simp
      · have hp : 0 < μ i := lt_of_le_of_ne (h3 i) (Ne.symm h)
        have hr : (√(μ i))⁻¹ * μ i * (√(μ i))⁻¹ = 1 := by
          have := Real.mul_self_sqrt (h3 i)
          have h0 : √(μ i) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
          field_simp
          nlinarith
        exact_mod_cast hr
    rw [hW]
    have h7 : nrm ((A * (U * g * Uᴴ)) *ᵥ y) ^ 2 =
        ∑ i, (if μ i = 0 then 0 else ‖(Uᴴ *ᵥ y) i‖ ^ 2) := by
      have : ((nrm ((A * (U * g * Uᴴ)) *ᵥ y) ^ 2 : ℝ) : ℂ) =
          ((∑ i, (if μ i = 0 then 0 else ‖(Uᴴ *ᵥ y) i‖ ^ 2) : ℝ) : ℂ) := by
        rw [nrm_mulVec_sq, h6, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← adj]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · simp
        · rw [one_mul, Complex.ofReal_pow, ← Complex.conj_mul']; rfl
      exact_mod_cast this
    have h8 : nrm y ^ 2 = ∑ i, ‖(Uᴴ *ᵥ y) i‖ ^ 2 := by
      have e : ((nrm (Uᴴ *ᵥ y) ^ 2 : ℝ) : ℂ) = ((nrm y ^ 2 : ℝ) : ℂ) := by
        rw [nrm_mulVec_sq, Matrix.conjTranspose_conjTranspose, h2, Matrix.one_mulVec, dot_self]
      have e' : nrm (Uᴴ *ᵥ y) ^ 2 = nrm y ^ 2 := by exact_mod_cast e
      rw [← e', nrm, EuclideanSpace.norm_sq_eq]
    refine (sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_
    rw [h7, h8]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  · have e : (U * g * Uᴴ * Aᴴ * A).trace = (g * (Uᴴ * (Aᴴ * A) * U)).trace := by
      rw [show U * g * Uᴴ * Aᴴ * A = U * (g * (Uᴴ * (Aᴴ * A))) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e, h4, h5]
    simp only [g, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (√(μ i))⁻¹ * μ i = √(μ i) := by
      rcases (h3 i).eq_or_lt with h | h
      · rw [← h]; simp
      · have h0 : √(μ i) ≠ 0 := (Real.sqrt_pos.2 h).ne'
        field_simp
        exact (Real.sq_sqrt (h3 i)).symm
    exact_mod_cast this

theorem traceNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ traceNorm A :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem re_trace_le (A : Matrix m n ℂ) {W : Matrix n m ℂ} (hW : Contr W) :
    (W * A).trace.re ≤ traceNorm A := (Complex.re_le_norm _).trans (norm_trace_le A hW)

theorem traceNorm_add (A B : Matrix m n ℂ) : traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨W, hW, h⟩ := exists_contr (A + B)
  have h1 : traceNorm (A + B) = (W * A).trace.re + (W * B).trace.re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, h, Complex.ofReal_re]
  rw [h1]
  exact add_le_add (re_trace_le A hW) (re_trace_le B hW)

theorem contr_neg {W : Matrix m n ℂ} (hW : Contr W) : Contr (-W) := by
  intro x
  have : nrm ((-W) *ᵥ x) = nrm (W *ᵥ x) := by
    rw [Matrix.neg_mulVec, nrm, nrm, WithLp.toLp_neg, norm_neg]
  rw [this]; exact hW x

theorem traceNorm_neg (A : Matrix m n ℂ) : traceNorm (-A) = traceNorm A := by
  have key : ∀ B : Matrix m n ℂ, traceNorm (-B) ≤ traceNorm B := by
    intro B
    obtain ⟨W, hW, h⟩ := exists_contr (-B)
    have h1 : traceNorm (-B) = ((-W) * B).trace.re := by
      rw [Matrix.neg_mul, ← Matrix.mul_neg, h, Complex.ofReal_re]
    rw [h1]
    exact re_trace_le B (contr_neg hW)
  refine le_antisymm (key A) ?_
  have := key (-A)
  rwa [neg_neg] at this

theorem sum_nrm_kraus {K : κ → Matrix m n ℂ} (hK : Complete K) (x : n → ℂ) :
    ∑ a, nrm (K a *ᵥ x) ^ 2 = nrm x ^ 2 := by
  have : ((∑ a, nrm (K a *ᵥ x) ^ 2 : ℝ) : ℂ) = ((nrm x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [nrm_mulVec_sq]
    rw [← dot_self, ← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
  exact_mod_cast this

/-- The adjoint of a trace-preserving Kraus map sends contractions to contractions. -/
theorem contr_kraus {K : κ → Matrix m n ℂ} (hK : Complete K) {W : Matrix m m ℂ} (hW : Contr W) :
    Contr (∑ a, (K a)ᴴ * W * K a) := by
  intro x
  set S := ∑ a, (K a)ᴴ * W * K a with hS
  have key : ∀ y, ‖star y ⬝ᵥ (S *ᵥ x)‖ ≤ nrm y * nrm x := by
    intro y
    have h1 : star y ⬝ᵥ (S *ᵥ x) = ∑ a, star (K a *ᵥ y) ⬝ᵥ (W *ᵥ (K a *ᵥ x)) := by
      rw [hS, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]
    calc ‖∑ a, star (K a *ᵥ y) ⬝ᵥ (W *ᵥ (K a *ᵥ x))‖
        ≤ ∑ a, nrm (K a *ᵥ y) * nrm (K a *ᵥ x) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (cs _ _).trans (mul_le_mul_of_nonneg_left (hW _) (nrm_nonneg _)))
      _ ≤ √(∑ a, nrm (K a *ᵥ y) ^ 2) * √(∑ a, nrm (K a *ᵥ x) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = nrm y * nrm x := by
          rw [sum_nrm_kraus hK, sum_nrm_kraus hK, Real.sqrt_sq (nrm_nonneg _),
            Real.sqrt_sq (nrm_nonneg _)]
  have h2 := key (S *ᵥ x)
  rw [dot_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h2
  rcases (nrm_nonneg (S *ᵥ x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact nrm_nonneg _
  · nlinarith

theorem trace_krausMap (K : κ → Matrix m n ℂ) (W : Matrix m m ℂ) (X : Matrix n n ℂ) :
    (W * krausMap K X).trace = ((∑ a, (K a)ᴴ * W * K a) * X).trace := by
  rw [krausMap, Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show W * (K a * X * (K a)ᴴ) = (W * K a * X) * (K a)ᴴ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem traceNorm_kraus {K : κ → Matrix m n ℂ} (hK : Complete K) (X : Matrix n n ℂ) :
    traceNorm (krausMap K X) ≤ traceNorm X := by
  obtain ⟨W, hW, h⟩ := exists_contr (krausMap K X)
  have h1 : traceNorm (krausMap K X) = ((∑ a, (K a)ᴴ * W * K a) * X).trace.re := by
    rw [← trace_krausMap, h, Complex.ofReal_re]
  rw [h1]
  exact re_trace_le X (contr_kraus hK hW)

theorem krausMap_sub (K : κ → Matrix m n ℂ) (X Y : Matrix n n ℂ) :
    krausMap K (X - Y) = krausMap K X - krausMap K Y := by
  simp only [krausMap, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem tDist_kraus {K : κ → Matrix m n ℂ} (hK : Complete K) (ρ σ : Matrix n n ℂ) :
    tDist (krausMap K ρ) (krausMap K σ) ≤ tDist ρ σ := by
  unfold tDist
  rw [← krausMap_sub]
  exact div_le_div_of_nonneg_right (traceNorm_kraus hK _) two_pos.le

theorem tDist_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (ρ σ : Matrix n n ℂ) :
    tDist (U * ρ * Uᴴ) (U * σ * Uᴴ) = tDist ρ σ := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
  have key : ∀ (V : Matrix n n ℂ), Vᴴ * V = 1 → ∀ ρ σ : Matrix n n ℂ,
      tDist (V * ρ * Vᴴ) (V * σ * Vᴴ) ≤ tDist ρ σ := by
    intro V hV ρ σ
    have := tDist_kraus (K := fun _ : Unit => V) (by simp [Complete, hV]) ρ σ
    simpa [krausMap] using this
  refine le_antisymm (key U h1 ρ σ) ?_
  have := key Uᴴ (by rw [Matrix.conjTranspose_conjTranspose, h2]) (U * ρ * Uᴴ) (U * σ * Uᴴ)
  have e : ∀ X : Matrix n n ℂ, Uᴴ * (U * X * Uᴴ) * Uᴴᴴ = X := by
    intro X
    rw [Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rwa [e, e] at this

theorem tDist_symm (ρ σ : Matrix n n ℂ) : tDist ρ σ = tDist σ ρ := by
  unfold tDist
  rw [← traceNorm_neg, neg_sub]

theorem tDist_triangle (ρ σ τ : Matrix n n ℂ) : tDist ρ τ ≤ tDist ρ σ + tDist σ τ := by
  unfold tDist
  have := traceNorm_add (ρ - σ) (σ - τ)
  rw [sub_add_sub_cancel] at this
  linarith

theorem proof_10_1 : claim_10_1 := by
  refine ⟨fun n _ _ U ρ σ hU => tDist_unitary hU ρ σ, ?_⟩
  rintro n m _ _ _ _ U Φ ρ σ hU ⟨r, K, hK, rfl⟩ _ _
  have := tDist_kraus hK (U * ρ * Uᴴ) (U * σ * Uᴴ)
  exact ⟨this, this.trans_eq (tDist_unitary hU ρ σ)⟩

end Nightfall.Realization
