import Nightfall.DiffPow
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Initial-form composition law (RCPP Theorem 2.1, subspace form)

For a family of ideals `I i` whose elements vanish to order `i` at the origin (`LowZero i`),
the degree-`i` initial forms are `initForms i (I i) = homogeneousComponent i (I i)`.
For block products the initial forms of `Σ_{i ≤ r} I_i · I'_{r-i}` in degree `r` are
`Σ_{i ≤ r} initForms i (I i) ⊗ initForms (r-i) (I' (r-i))` (as the span of products of
renamed forms). With `obstruction_block` this is the subspace form of the multiplicative
certified series: `(J_r(A×B))_r = Σ_i (J_i(A))_i ⊗ (J_{r-i}(B))_{r-i}`.
-/

open MvPolynomial Nightfall.Composition Nightfall.Calculus

set_option linter.unusedSectionVars false

namespace Nightfall.RCPP

variable {K : Type*} [Field K]

section Helpers

variable {σ : Type*}

theorem deg_sum_eq (β : σ →₀ ℕ) : β.sum (fun _ e => e) = β.degree := by
  rw [Finsupp.degree_apply]; rfl

theorem lowZero_iff_support {r : ℕ} {G : MvPolynomial σ K} :
    LowZero r G ↔ ∀ d ∈ G.support, r ≤ d.degree := by
  constructor
  · intro h d hd
    by_contra hlt
    exact (mem_support_iff.mp hd) (h d (by rw [deg_sum_eq]; omega))
  · intro h β hβ
    by_contra hne
    have := h β (mem_support_iff.mpr hne)
    rw [deg_sum_eq] at hβ
    omega

theorem LowZero.add {r : ℕ} {F G : MvPolynomial σ K} (hF : LowZero r F) (hG : LowZero r G) :
    LowZero r (F + G) := by
  intro β hβ; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF β hβ, hG β hβ, add_zero]

theorem LowZero.zero (r : ℕ) : LowZero r (0 : MvPolynomial σ K) := by
  intro β _; simp

theorem LowZero.mono {r s : ℕ} (h : s ≤ r) {G : MvPolynomial σ K} (hG : LowZero r G) :
    LowZero s G := fun β hβ => hG β (by omega)

theorem homogeneousComponent_eq_zero_of_lowZero {r : ℕ} {G : MvPolynomial σ K}
    (h : LowZero (r + 1) G) : homogeneousComponent r G = 0 := by
  ext d
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hd
  · exact h d (by rw [deg_sum_eq, hd]; omega)
  · rfl

/-- `G − homogeneousComponent r G` vanishes to order `r + 1` when `G` vanishes to order `r`. -/
theorem lowZero_sub_component {r : ℕ} {G : MvPolynomial σ K} (h : LowZero r G) :
    LowZero (r + 1) (G - homogeneousComponent r G) := by
  intro β hβ
  rw [coeff_sub, coeff_homogeneousComponent]
  rw [deg_sum_eq] at hβ
  split_ifs with hd
  · ring
  · rw [h β (by rw [deg_sum_eq]; omega), sub_zero]

theorem lowZero_homogeneous {r : ℕ} {G : MvPolynomial σ K} (h : G.IsHomogeneous r) :
    LowZero r G := by
  rw [lowZero_iff_support]
  intro d hd
  have := h (mem_support_iff.mp hd)
  rw [← this]; exact le_of_eq (by rw [Finsupp.degree_eq_weight_one]; rfl)

/-- **Lowest components multiply.** -/
theorem homogeneousComponent_mul_of_lowZero {i j : ℕ} {P Q : MvPolynomial σ K}
    (hP : LowZero i P) (hQ : LowZero j Q) :
    homogeneousComponent (i + j) (P * Q) = homogeneousComponent i P * homogeneousComponent j Q := by
  set Pi := homogeneousComponent i P
  set Qj := homogeneousComponent j Q
  have hPi : Pi.IsHomogeneous i := homogeneousComponent_isHomogeneous i P
  have hQj : Qj.IsHomogeneous j := homogeneousComponent_isHomogeneous j Q
  have e : P * Q = Pi * Qj + ((P - Pi) * Qj + P * (Q - Qj)) := by ring
  rw [e, map_add, homogeneousComponent_eq_self (hPi.mul hQj)]
  have h1 : LowZero (i + j + 1) ((P - Pi) * Qj) := by
    have := (lowZero_sub_component hP).mul (lowZero_homogeneous hQj)
    simpa [add_right_comm] using this
  have h2 : LowZero (i + j + 1) (P * (Q - Qj)) := by
    have := hP.mul (lowZero_sub_component hQ)
    simpa [add_assoc] using this
  rw [homogeneousComponent_eq_zero_of_lowZero (LowZero.add h1 h2), add_zero]

/-- Multiplying by any polynomial keeps only its constant term in the lowest component. -/
theorem homogeneousComponent_mul_left_of_lowZero {r : ℕ} (c : MvPolynomial σ K)
    {G : MvPolynomial σ K} (hG : LowZero r G) :
    homogeneousComponent r (c * G) = C (c.coeff 0) * homogeneousComponent r G := by
  have := homogeneousComponent_mul_of_lowZero (i := 0) (j := r) (P := c) (Q := G)
    (fun β hβ => absurd hβ (Nat.not_lt_zero _)) hG
  rw [zero_add] at this
  rw [this, homogeneousComponent_zero]

theorem lowZero_iff_component {r : ℕ} {G : MvPolynomial σ K} :
    LowZero r G ↔ ∀ n < r, homogeneousComponent n G = 0 := by
  constructor
  · intro h n hn
    ext d
    rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hd
    · exact h d (by rw [deg_sum_eq, hd]; exact hn)
    · rfl
  · intro h β hβ
    rw [deg_sum_eq] at hβ
    have := congrArg (fun p => p.coeff β) (h β.degree hβ)
    simp only [coeff_homogeneousComponent] at this
    simpa using this

end Helpers

section Rename

variable {σ τ : Type*}

/-- Renaming variables commutes with taking homogeneous components. -/
theorem homogeneousComponent_rename (f : σ → τ) (n : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent n (rename f p) = rename f (homogeneousComponent n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [rename_monomial]
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial (n := (u.mapDomain f).degree) c rfl),
      homogeneousComponent_of_mem (isHomogeneous_monomial (n := u.degree) c rfl),
      Finsupp.degree_mapDomain]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem LowZero.rename {r : ℕ} {p : MvPolynomial σ K} (h : LowZero r p) (f : σ → τ) :
    LowZero r (rename f p) := by
  rw [lowZero_iff_component] at h ⊢
  intro n hn
  rw [homogeneousComponent_rename, h n hn, map_zero]

end Rename

section InitialForms

variable {σ τ : Type*}

/-- The degree-`d` initial forms of an ideal: the image of `I` under the degree-`d`
homogeneous component (a `K`-subspace). -/
noncomputable def initForms (d : ℕ) (I : Ideal (MvPolynomial σ K)) :
    Submodule K (MvPolynomial σ K) :=
  (I.restrictScalars K).map (homogeneousComponent d)

theorem mem_initForms {d : ℕ} {I : Ideal (MvPolynomial σ K)} {x : MvPolynomial σ K} :
    x ∈ initForms d I ↔ ∃ f ∈ I, homogeneousComponent d f = x := by
  simp [initForms]

/-- The ideal of polynomials vanishing to order `r` whose degree-`r` component lies in `T`. -/
noncomputable def certIdeal (r : ℕ) (T : Submodule K (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) where
  carrier := {x | LowZero r x ∧ homogeneousComponent r x ∈ T}
  add_mem' := by
    intro x y hx hy
    exact ⟨LowZero.add hx.1 hy.1, by rw [map_add]; exact T.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨LowZero.zero r, by rw [map_zero]; exact T.zero_mem⟩
  smul_mem' := by
    intro c x hx
    refine ⟨hx.1.mul_left c, ?_⟩
    rw [smul_eq_mul, homogeneousComponent_mul_left_of_lowZero c hx.1, C_mul']
    exact T.smul_mem _ hx.2

theorem mem_certIdeal {r : ℕ} {T : Submodule K (MvPolynomial σ K)} {x : MvPolynomial σ K} :
    x ∈ certIdeal r T ↔ LowZero r x ∧ homogeneousComponent r x ∈ T := Iff.rfl

theorem map_mul_map_eq_span (I : Ideal (MvPolynomial σ K)) (I' : Ideal (MvPolynomial τ K)) :
    Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) I * Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) I' =
      Ideal.span {x | ∃ a ∈ I, ∃ b ∈ I', x = rename Sum.inl a * rename Sum.inr b} := by
  rw [Ideal.map, Ideal.map, Ideal.span_mul_span]
  congr 1
  ext x
  simp only [Set.mem_mul, Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩

/-- One bidegree block: products of ideals vanishing to orders `i` and `j` land in the
certificate ideal for `tens` of their initial forms. -/
theorem map_mul_map_le_certIdeal {i j : ℕ} (I : Ideal (MvPolynomial σ K))
    (I' : Ideal (MvPolynomial τ K)) (hI : ∀ f ∈ I, LowZero i f) (hI' : ∀ g ∈ I', LowZero j g)
    (T : Submodule K (MvPolynomial (σ ⊕ τ) K)) (hT : tens (initForms i I) (initForms j I') ≤ T) :
    Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) I * Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) I' ≤
      certIdeal (i + j) T := by
  rw [map_mul_map_eq_span, Ideal.span_le]
  rintro x ⟨a, ha, b, hb, rfl⟩
  refine ⟨LowZero.mul (LowZero.rename (hI a ha) _) (LowZero.rename (hI' b hb) _), ?_⟩
  rw [homogeneousComponent_mul_of_lowZero (LowZero.rename (hI a ha) _) (LowZero.rename (hI' b hb) _),
    homogeneousComponent_rename, homogeneousComponent_rename]
  apply hT
  apply Submodule.subset_span
  exact ⟨_, mem_initForms.mpr ⟨a, ha, rfl⟩, _, mem_initForms.mpr ⟨b, hb, rfl⟩, rfl⟩

/-- **Initial-form composition law.** If every element of `I i` vanishes to order `i` and
every element of `I' j` to order `j`, the degree-`r` initial forms of
`Σ_{i ≤ r} I_i · I'_{r-i}` (left and right variables renamed apart) are exactly
`Σ_{i ≤ r} in_i(I_i) ⊗ in_{r-i}(I'_{r-i})`. -/
theorem initForms_block (I : ℕ → Ideal (MvPolynomial σ K)) (I' : ℕ → Ideal (MvPolynomial τ K))
    (hI : ∀ i, ∀ f ∈ I i, LowZero i f) (hI' : ∀ j, ∀ g ∈ I' j, LowZero j g) (r : ℕ) :
    initForms r (⨆ i ∈ Finset.range (r + 1),
        Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) (I i) *
          Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) (I' (r - i))) =
      ⨆ i ∈ Finset.range (r + 1), tens (initForms i (I i)) (initForms (r - i) (I' (r - i))) := by
  set T := ⨆ i ∈ Finset.range (r + 1), tens (initForms i (I i)) (initForms (r - i) (I' (r - i)))
  apply le_antisymm
  · -- every element of the sum lies in `certIdeal r T`
    have hle : (⨆ i ∈ Finset.range (r + 1),
        Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) (I i) *
          Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) (I' (r - i))) ≤ certIdeal r T := by
      refine iSup₂_le fun i hi => ?_
      have hir : i + (r - i) = r := by
        have := Finset.mem_range.mp hi; omega
      have := map_mul_map_le_certIdeal (I i) (I' (r - i)) (hI i) (hI' (r - i)) T
        (le_iSup₂_of_le i hi le_rfl)
      rwa [hir] at this
    rintro x hx
    obtain ⟨f, hf, rfl⟩ := mem_initForms.mp hx
    exact (hle hf).2
  · refine iSup₂_le fun i hi => ?_
    have hir : i + (r - i) = r := by
      have := Finset.mem_range.mp hi; omega
    rw [tens, Submodule.span_le]
    rintro x ⟨a', ha', b', hb', rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_initForms.mp ha'
    obtain ⟨b, hb, rfl⟩ := mem_initForms.mp hb'
    refine mem_initForms.mpr ⟨rename Sum.inl a * rename Sum.inr b, ?_, ?_⟩
    · have hmem : rename Sum.inl a * rename Sum.inr b ∈
          Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) (I i) *
            Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) (I' (r - i)) :=
        Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.mem_map_of_mem _ hb)
      exact (le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.range (r + 1)) =>
        Ideal.map (rename (Sum.inl : σ → σ ⊕ τ)) (I i) *
          Ideal.map (rename (Sum.inr : τ → σ ⊕ τ)) (I' (r - i))) i hi le_rfl) hmem
    · have := homogeneousComponent_mul_of_lowZero (LowZero.rename (hI i a ha) (Sum.inl : σ → σ ⊕ τ))
        (LowZero.rename (hI' (r - i) b hb) (Sum.inr : τ → σ ⊕ τ))
      rw [hir] at this
      rw [this, homogeneousComponent_rename, homogeneousComponent_rename]

/-- For an ideal closed under homogeneous components,
the degree-`r` initial forms are exactly its degree-`r` homogeneous part `(I)_r`. -/
theorem initForms_eq_homogeneousPart {r : ℕ} {I : Ideal (MvPolynomial σ K)}
    (hhom : ∀ f ∈ I, ∀ n, homogeneousComponent n f ∈ I) :
    initForms r I = I.restrictScalars K ⊓ homogeneousSubmodule σ K r := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_initForms.mp hx
    exact ⟨hhom f hf r, homogeneousComponent_isHomogeneous r f⟩
  · rintro x ⟨hxI, hxh⟩
    exact mem_initForms.mpr ⟨x, hxI, homogeneousComponent_eq_self hxh⟩

end InitialForms

section Obstruction

variable {σ' τ' ι κ : Type*} [Fintype ι] [Fintype κ]

theorem translate_zero_apply (f : MvPolynomial σ' K) : translate (0 : σ' → K) f = f := by
  have h : translate (0 : σ' → K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro k; simp [translate]
  rw [h]; rfl

/-- If the origin is a message point, every certificate in `J_r` vanishes to order `r` there. -/
theorem lowZero_of_mem_obstruction [DecidableEq K] [Infinite K] (φ : ι → MvPolynomial σ' K)
    (hφ : IsAffineCode φ) {A : Set (σ' → K)} (h0 : (0 : σ' → K) ∈ A) {r : ℕ}
    {f : MvPolynomial σ' K} (hf : f ∈ obstruction φ A r) : LowZero r f := by
  have := (obstruction_le_diffPow φ hφ A r hf) 0 h0
  rwa [translate_zero_apply] at this

/-- **Product law for certified initial forms (RCPP Theorem 2.1, subspace form).** For affine
codes with the origin among the message points, the degree-`r` initial forms of
`J_r(A × B; Φ ⊕ Ψ)` are `Σ_{i ≤ r} in_i J_i(A) ⊗ in_{r-i} J_{r-i}(B)`. -/
theorem initForms_obstruction_block [DecidableEq K] [Infinite K]
    (φ : ι → MvPolynomial σ' K) (ψ : κ → MvPolynomial τ' K)
    (hφ : IsAffineCode φ) (hψ : IsAffineCode ψ)
    {A : Set (σ' → K)} {B : Set (τ' → K)} (hA : (0 : σ' → K) ∈ A) (hB : (0 : τ' → K) ∈ B)
    (r : ℕ) :
    initForms r (obstruction (blockCode φ ψ) (prodSet A B) r) =
      ⨆ i ∈ Finset.range (r + 1),
        tens (initForms i (obstruction φ A i)) (initForms (r - i) (obstruction ψ B (r - i))) := by
  rw [obstruction_block]
  exact initForms_block (fun i => obstruction φ A i) (fun j => obstruction ψ B j)
    (fun i _ hf => lowZero_of_mem_obstruction φ hφ hA hf)
    (fun j _ hg => lowZero_of_mem_obstruction ψ hψ hB hg) r

end Obstruction

end Nightfall.RCPP
