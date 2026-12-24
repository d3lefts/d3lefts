import DRP10

/-! # Theorem 10.4: exact recovery from a flagged instrument -/

open scoped Matrix Kronecker ComplexOrder

namespace Nightfall.Realization

section Lemmas
variable {l p κ ι : Type} [Fintype l] [Fintype p] [Fintype κ] [Fintype ι] [DecidableEq l]
  [DecidableEq p] [DecidableEq κ]

theorem isCPTP_of {K : ι → Matrix l p ℂ} (h : Complete K) : IsCPTP (krausMap K) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => K (e.symm i), ?_, ?_⟩
  · unfold Complete at h ⊢
    rw [← h]
    exact e.symm.sum_comp fun a => (K a)ᴴ * K a
  · funext X
    exact (e.symm.sum_comp fun a => K a * X * (K a)ᴴ).symm

theorem kraus_comp (R : ι → Matrix l p ℂ) (N : κ → Matrix p l ℂ) (ρ : Matrix l l ℂ) :
    krausMap R (krausMap N ρ) = ∑ i, ∑ a, (R i * N a) * ρ * (R i * N a)ᴴ := by
  unfold krausMap
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem scalar_kraus (r : ι → κ → ℂ) (ρ : Matrix l l ℂ) :
    ∑ i, ∑ a, (r i a • (1 : Matrix l l ℂ)) * ρ * (r i a • (1 : Matrix l l ℂ))ᴴ =
      (∑ i, ∑ a, r i a * star (r i a)) • ρ := by
  simp only [Finset.sum_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

/-- Kraus operators of the identity on all states are scalars. -/
theorem kraus_id_scalar [Nonempty l] (L : ι → Matrix l l ℂ)
    (h : ∀ ρ : Matrix l l ℂ, IsState ρ → krausMap L ρ = ρ) :
    ∃ r : ι → ℂ, ∀ i, L i = r i • 1 := by
  have hpure : ∀ v : l → ℂ, star v ⬝ᵥ v = 1 → IsState (ketbra v) := by
    intro v hv
    refine ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
    rw [ketbra, Matrix.trace_vecMulVec, dotProduct_comm, hv]
  -- off-diagonal entries vanish
  have hoff : ∀ i s t, t ≠ s → L i t s = 0 := by
    intro i s t hts
    have h1 := h _ (hpure (Pi.single s 1) (by simp))
    have h2 := congrFun (congrFun h1 t) t
    simp only [krausMap, ketbra, Matrix.sum_apply, kraus_vecMulVec] at h2
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.single_eq_of_ne hts, zero_mul] at h2
    have h3 : ∑ j, ‖L j t s‖ ^ 2 = 0 := by
      have : ((∑ j, ‖L j t s‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← h2]; push_cast
        exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj' _).symm
      exact_mod_cast this
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  -- products of diagonal entries
  have hdiag : ∀ s t, ∑ i, L i s s * star (L i t t) = 1 := by
    intro s t
    have hN : (0 : ℝ) < Fintype.card l := Nat.cast_pos.2 Fintype.card_pos
    have hNc : ((Fintype.card l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    have hq : (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) =
        ((Fintype.card l : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le, Complex.ofReal_inv]
    set v : l → ℂ := fun _ => (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) with hv
    have h1 := h _ (hpure v (by
      simp only [dotProduct, hv, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, hq,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast at hNc ⊢
      exact mul_inv_cancel₀ hNc))
    have h2 := congrFun (congrFun h1 s) t
    simp only [krausMap, ketbra, Matrix.sum_apply, kraus_vecMulVec] at h2
    have h3 : ∀ i s, (L i *ᵥ v) s = L i s s * (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) := by
      intro i s
      show ∑ x, L i s x * v x = _
      rw [Finset.sum_eq_single s]
      · intro x _ hx; rw [hoff i x s (Ne.symm hx), zero_mul]
      · simp
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, h3] at h2
    have h4 : (∑ i, L i s s * star (L i t t)) * ((Fintype.card l : ℝ) : ℂ)⁻¹ =
        ((Fintype.card l : ℝ) : ℂ)⁻¹ := by
      have e1 : v s * star (v t) = ((Fintype.card l : ℝ) : ℂ)⁻¹ := by
        simp only [hv, Complex.star_def, Complex.conj_ofReal, hq]
      rw [e1] at h2
      refine Eq.trans ?_ h2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 : star (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) = (((√(Fintype.card l : ℝ))⁻¹ : ℝ) : ℂ) :=
        Complex.conj_ofReal _
      rw [star_mul', e2, ← hq]
      ring
    exact mul_right_cancel₀ (inv_ne_zero hNc) (h4.trans (one_mul _).symm)
  obtain ⟨s₀⟩ := ‹Nonempty l›
  refine ⟨fun i => L i s₀ s₀, fun i => ?_⟩
  have heq : ∀ s, L i s s = L i s₀ s₀ := by
    intro s
    have h3 : ∑ j, ‖L j s s - L j s₀ s₀‖ ^ 2 = 0 := by
      have : ((∑ j, ‖L j s s - L j s₀ s₀‖ ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        have e : ∀ j, ((‖L j s s - L j s₀ s₀‖ : ℝ) : ℂ) ^ 2 = L j s s * star (L j s s) -
            L j s s * star (L j s₀ s₀) - L j s₀ s₀ * star (L j s s) +
              L j s₀ s₀ * star (L j s₀ s₀) := by
          intro j
          rw [← Complex.mul_conj', map_sub]
          simp only [Complex.star_def]; ring
        simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hdiag]
        norm_num
      exact_mod_cast this
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
  ext s t
  by_cases hst : s = t
  · subst hst; simp [heq s]
  · simp [hoff i t s hst, Matrix.one_apply_ne hst]

/-- The Knill–Laflamme criterion for a channel `N` out of the logical space. -/
theorem knill_laflamme [Nonempty l] (N : κ → Matrix p l ℂ) (hN : Complete N) :
    (∃ 𝒱 : Matrix p p ℂ → Matrix l l ℂ, IsCPTP 𝒱 ∧ ∀ ρ, IsState ρ → 𝒱 (krausMap N ρ) = ρ) ↔
      ∃ c : κ → κ → ℂ, ∀ a b, (N a)ᴴ * N b = c a b • 1 := by
  constructor
  · rintro ⟨_, ⟨r, R, hR, rfl⟩, h⟩
    obtain ⟨z, hz⟩ := kraus_id_scalar (fun i : Fin r × κ => R i.1 * N i.2) fun ρ hρ => by
      rw [← h ρ hρ, h ρ hρ, krausMap, Fintype.sum_prod_type]
      exact (kraus_comp R N ρ).symm.trans (h ρ hρ)
    refine ⟨fun a b => ∑ i, star (z (i, a)) * z (i, b), fun a b => ?_⟩
    have e : (N a)ᴴ * N b = ∑ i, (R i * N a)ᴴ * (R i * N b) := by
      calc (N a)ᴴ * N b = (N a)ᴴ * (∑ i, (R i)ᴴ * R i) * N b := by
            rw [show ∑ i, (R i)ᴴ * R i = 1 from hR, Matrix.mul_one]
        _ = _ := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show R i * N a = z (i, a) • 1 from hz (i, a), show R i * N b = z (i, b) • 1 from hz (i, b),
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul]
  · rintro ⟨c, hc⟩
    obtain ⟨s₀⟩ := ‹Nonempty l›
    let G : Matrix p κ ℂ := Matrix.of fun x a => N a x s₀
    have hG : ∀ a b, (Gᴴ * G) a b = c a b := by
      intro a b
      have h1 := congrFun (congrFun (hc a b) s₀) s₀
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
      rw [← h1]; rfl
    obtain ⟨U, μ, h1, h2, h3, h4, -⟩ := svd_data G
    set g : κ → ℂ := fun k => ((√(μ k) : ℝ) : ℂ) with hg
    have hgg : ∀ k, g k * g k = (μ k : ℂ) := fun k => by
      rw [hg]; simp only; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h3 k)]
    have hgs : ∀ k, star (g k) = g k := fun k => by simp [hg]
    have h5 : Uᴴ * (Gᴴ * G) = Matrix.diagonal (fun k => (μ k : ℂ)) * Uᴴ := by
      rw [← h4]
      calc Uᴴ * (Gᴴ * G) = Uᴴ * (Gᴴ * G) * (U * Uᴴ) := by rw [h2, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    let F : κ → Matrix p l ℂ := fun k => ∑ b, U b k • N b
    have hF : ∀ k, (F k)ᴴ = ∑ b, Uᴴ k b • (N b)ᴴ := by
      intro k
      simp only [F, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]; rfl
    have hFN : ∀ k a, (F k)ᴴ * N a = ((μ k : ℂ) * Uᴴ k a) • 1 := by
      intro k a
      rw [hF, Matrix.sum_mul]
      simp only [Matrix.smul_mul, hc, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      have := congrFun (congrFun h5 k) a
      rw [Matrix.diagonal_mul] at this
      rw [← this, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun b _ => by rw [hG]
    have hFF : ∀ k j, (F k)ᴴ * F j = (if k = j then (μ k : ℂ) else 0) • 1 := by
      intro k j
      simp only [F, Matrix.mul_sum, Matrix.mul_smul]
      have : ∀ b, (∑ b, U b k • N b)ᴴ * N b = ((μ k : ℂ) * Uᴴ k b) • 1 := hFN k
      simp only [this, smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      have h6 := congrFun (congrFun h1 k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h6
      calc ∑ b, U b j * ((μ k : ℂ) * Uᴴ k b) = (μ k : ℂ) * ∑ b, Uᴴ k b * U b j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by rw [h6]; split_ifs <;> simp
    have hF0 : ∀ k, μ k = 0 → F k = 0 := by
      intro k hk
      have := hFF k k
      rw [if_pos rfl, hk, Complex.ofReal_zero, zero_smul] at this
      exact Matrix.conjTranspose_mul_self_eq_zero.1 this
    have hNF : ∀ a, N a = ∑ k, Uᴴ k a • F k := by
      intro a
      simp only [F, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      rw [Finset.sum_eq_single a]
      · have h6 := congrFun (congrFun h2 a) a
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h6
        have : ∑ k, Uᴴ k a * U a k = 1 := by
          rw [← h6]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [this, one_smul]
      · intro b _ hb
        have h6 := congrFun (congrFun h2 b) a
        rw [Matrix.mul_apply, Matrix.one_apply_ne hb] at h6
        have : ∑ k, Uᴴ k a * U b k = 0 := by
          rw [← h6]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [this, zero_smul]
      · simp
    let R : κ → Matrix l p ℂ := fun k => (g k)⁻¹ • (F k)ᴴ
    have hRh : ∀ k, (R k)ᴴ = (g k)⁻¹ • F k := by
      intro k
      simp only [R, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_inv₀, hgs]
    have hg0 : ∀ k, g k = 0 → μ k = 0 := by
      intro k hk
      have := hgg k
      rw [hk, zero_mul] at this
      exact_mod_cast this.symm
    have hRN : ∀ k a, R k * N a = (g k * Uᴴ k a) • 1 := by
      intro k a
      simp only [R, Matrix.smul_mul, hFN, smul_smul]
      congr 1
      by_cases hk : g k = 0
      · simp [hk, hg0 k hk]
      · rw [← hgg]; field_simp
    let P : Matrix p p ℂ := ∑ k, (R k)ᴴ * R k
    have hPh : Pᴴ = P := by
      simp only [P, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have hPF : ∀ j, P * F j = F j := by
      intro j
      by_cases hj : μ j = 0
      · rw [hF0 j hj, Matrix.mul_zero]
      have hgj : g j ≠ 0 := by
        intro h0; exact hj (hg0 j h0)
      simp only [P, Matrix.sum_mul]
      rw [Finset.sum_eq_single j]
      · rw [Matrix.mul_assoc, hRh]
        simp only [R, Matrix.smul_mul, hFF, if_true, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        rw [← hgg]
        have : (g j)⁻¹ * (g j * g j) * (g j)⁻¹ = 1 := by field_simp
        rw [this, one_smul]
      · intro k _ hk
        rw [Matrix.mul_assoc]
        simp only [R, Matrix.smul_mul, hFF, if_neg hk, zero_smul, smul_zero, Matrix.mul_zero]
      · simp
    have hPP : P * P = P := by
      calc P * P = ∑ k, P * ((R k)ᴴ * R k) := by
            rw [← Matrix.mul_sum]
        _ = ∑ k, (R k)ᴴ * R k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hRh, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hPF]
    have hPN : ∀ a, (1 - P) * N a = 0 := by
      intro a
      rw [Matrix.sub_mul, Matrix.one_mul, hNF, Matrix.mul_sum]
      simp only [Matrix.mul_smul, hPF, sub_self]
    let T : p → Matrix l p ℂ := fun s => Matrix.single s₀ s (1 : ℂ) * (1 - P)
    have hT : ∑ s, (T s)ᴴ * T s = 1 - P := by
      have e : ∀ s, (T s)ᴴ * T s = (1 - P) * Matrix.single s s (1 : ℂ) * (1 - P) := by
        intro s
        simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_single, star_one,
          Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
        have key : Matrix.single s s₀ (1 : ℂ) * Matrix.single s₀ s (1 : ℂ) = Matrix.single s s 1 := by
          rw [Matrix.single_mul_single_same, mul_one]
        rw [← key]
        simp only [Matrix.mul_assoc]
      simp only [e]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have h1' : ∑ s : p, Matrix.single s s (1 : ℂ) = 1 := by
        ext i j
        rw [Matrix.sum_apply]
        simp only [Matrix.single_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          exact Finset.sum_eq_zero fun s _ => if_neg fun h => hij (h.1.symm.trans h.2)
      rw [h1', Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]
      simp
    have hV : Complete (Sum.elim R T) := by
      unfold Complete
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hT]
      show P + (1 - P) = 1
      abel
    refine ⟨krausMap (Sum.elim R T), isCPTP_of hV, fun ρ _ => ?_⟩
    rw [kraus_comp, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hTN : ∀ s a, T s * N a = 0 := by
      intro s a
      simp only [T]
      rw [Matrix.mul_assoc, hPN, Matrix.mul_zero]
    simp only [hTN, hRN, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
    rw [scalar_kraus]
    have hone : ∑ k, ∑ a, g k * Uᴴ k a * star (g k * Uᴴ k a) = 1 := by
      have e1 : ∀ k, ∑ a, g k * Uᴴ k a * star (g k * Uᴴ k a) = (μ k : ℂ) := by
        intro k
        have h6 := congrFun (congrFun h1 k) k
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h6
        calc ∑ a, g k * Uᴴ k a * star (g k * Uᴴ k a) = g k * g k * ∑ a, Uᴴ k a * U a k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [star_mul', hgs, Matrix.conjTranspose_apply, star_star]; ring
          _ = _ := by rw [h6, mul_one, hgg]
      simp only [e1]
      have e2 : (Uᴴ * (Gᴴ * G) * U).trace = ∑ k, (μ k : ℂ) := by
        rw [h4, Matrix.trace_diagonal]
      rw [← e2, trace_conj h2]
      have e3 := congrFun (congrFun hN s₀) s₀
      rw [Matrix.one_apply_eq, Matrix.sum_apply] at e3
      rw [← e3]
      rfl
    rw [hone, one_smul]

end Lemmas

theorem proof_10_4 : claim_10_4 := by
  intro l m n E 𝒜 _ _ _ _ _ _ _ _ _ _ _ K J hK hJ
  let N : E × 𝒜 → Matrix (m × E) l ℂ := fun a => flagK K a * J
  have hNN : ∀ a b, (N a)ᴴ * N b =
      if a.1 = b.1 then Jᴴ * (K a.1 a.2)ᴴ * K b.1 b.2 * J else 0 := by
    intro a b
    have e : (N a)ᴴ * N b = Jᴴ * ((flagK K a)ᴴ * flagK K b) * J := by
      simp only [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, flagK_mul]
    split_ifs
    · simp only [Matrix.mul_assoc]
    · simp
  have hN : Complete N := by
    have h1 := flagK_complete hK
    unfold Complete at h1 ⊢
    have e : ∀ a, (N a)ᴴ * N a = Jᴴ * ((flagK K a)ᴴ * flagK K a) * J := by
      intro a; simp only [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h1, Matrix.mul_one, hJ]
  have hout : ∀ ρ, flagOut K (J * ρ * Jᴴ) = krausMap N ρ := by
    intro ρ
    rw [flagOut_eq]
    unfold krausMap
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · simp only [hout]
    rw [knill_laflamme N hN]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun e α β => c (e, α) (e, β), fun e α β => ?_⟩
      have := hc (e, α) (e, β)
      rw [hNN, if_pos rfl] at this
      exact this
    · rintro ⟨c, hc⟩
      refine ⟨fun a b => if a.1 = b.1 then c a.1 a.2 b.2 else 0, ?_⟩
      rintro ⟨e, α⟩ ⟨e', β⟩
      rw [hNN]
      by_cases h : e = e'
      · subst h; simp only [if_true]; exact hc e α β
      · simp [h]
  · rintro ⟨c, hc⟩ ρ σ hρ hσ e
    have key : ∀ τ : Matrix l l ℂ, IsState τ →
        (krausMap (K e) (J * τ * Jᴴ)).trace = ∑ α, c e α α := by
      intro τ hτ
      unfold krausMap
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have e1 : K e α * (J * τ * Jᴴ) * (K e α)ᴴ = (K e α * J * τ) * (Jᴴ * (K e α)ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [e1, Matrix.trace_mul_comm]
      have e2 : Jᴴ * (K e α)ᴴ * (K e α * J * τ) = Jᴴ * (K e α)ᴴ * K e α * J * τ := by
        simp only [Matrix.mul_assoc]
      rw [e2, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hτ.2, smul_eq_mul, mul_one]
    rw [key ρ hρ, key σ hσ]

end Nightfall.Realization
