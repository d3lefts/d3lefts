import RCTorDefs
import Mathlib

/-! # The restriction defect of two ideals as a cokernel of Tor modules -/

open CategoryTheory TensorProduct

set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Linear

variable {R : Type} [CommRing R]

/-- Exactness of `A → B → C → D` at `B` and `C` identifies `coker (A → B)` with `ker (C → D)`. -/
theorem coker_equiv_ker {A B C D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] (g : A →ₗ[R] B)
    (d : B →ₗ[R] C) (f : C →ₗ[R] D) (h1 : Function.Exact g d) (h2 : Function.Exact d f) :
    Nonempty ((B ⧸ LinearMap.range g) ≃ₗ[R] LinearMap.ker f) :=
  ⟨((Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp h1).symm).trans
    d.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h2).symm)⟩

theorem coker_congr {A B A' B' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] (g : A →ₗ[R] B)
    (g' : A' →ₗ[R] B') (e₁ : A ≃ₗ[R] A') (e₂ : B ≃ₗ[R] B') (h : ∀ a, e₂ (g a) = g' (e₁ a)) :
    Nonempty ((B ⧸ LinearMap.range g) ≃ₗ[R] B' ⧸ LinearMap.range g') := by
  refine ⟨Submodule.Quotient.equiv _ _ e₂ ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨e₁ a, (h a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨g (e₁.symm a), ⟨_, rfl⟩, ?_⟩
    have := h (e₁.symm a)
    rw [e₁.apply_symm_apply] at this
    exact this

theorem ker_congr {A B A' B' : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] (f : A →ₗ[R] B)
    (f' : A' →ₗ[R] B') (e₁ : A ≃ₗ[R] A') (e₂ : B ≃ₗ[R] B') (h : ∀ a, e₂ (f a) = f' (e₁ a)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') := by
  refine ⟨LinearEquiv.ofSubmodules e₁ _ _ ?_⟩
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    show f' (e₁ a) = 0
    have ha : f a = 0 := ha
    rw [← h, ha, map_zero]
  · intro hy
    have hy : f' y = 0 := hy
    refine ⟨e₁.symm y, ?_, e₁.apply_symm_apply y⟩
    show f (e₁.symm y) = 0
    apply e₂.injective
    rw [h, e₁.apply_symm_apply, hy, map_zero]

theorem quotient_equiv_ker {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (θ : A →ₗ[R] B) (G : B →ₗ[R] C)
    {K L : Submodule R A} (hs : ∀ t, ∃ a, θ a = t) (hK : ∀ a, θ a = 0 ↔ a ∈ K)
    (hL : ∀ a, G (θ a) = 0 ↔ a ∈ L) :
    Nonempty ((↥L ⧸ K.submoduleOf L) ≃ₗ[R] LinearMap.ker G) := by
  let φ : L →ₗ[R] LinearMap.ker G :=
    LinearMap.codRestrict _ (θ.comp L.subtype) fun a => (hL a.1).mpr a.2
  have hsurj : Function.Surjective φ := by
    rintro ⟨t, ht⟩
    obtain ⟨a, rfl⟩ := hs t
    exact ⟨⟨a, (hL a).mp ht⟩, rfl⟩
  have hker : K.submoduleOf L = LinearMap.ker φ := by
    ext a
    rw [LinearMap.mem_ker, ← Subtype.coe_inj]
    exact (hK a.1).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end Linear

section LongExact

variable {R : Type} [CommRing R]

/-- The complex `X ⊗ P`. -/
noncomputable abbrev tensorComplex (X : ModuleCat.{0} R) (P : ChainComplex (ModuleCat.{0} R) ℕ) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  (((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj X).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj P

/-- The map `X ⊗ P → Y ⊗ P`. -/
noncomputable abbrev tensorComplexMap {X Y : ModuleCat.{0} R} (f : X ⟶ Y)
    (P : ChainComplex (ModuleCat.{0} R) ℕ) : tensorComplex X P ⟶ tensorComplex Y P :=
  (NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).map f)
    (ComplexShape.down ℕ)).app P

theorem tensorComplexMap_comp_zero {X Y Z : ModuleCat.{0} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f ≫ g = 0) (P : ChainComplex (ModuleCat.{0} R) ℕ) :
    tensorComplexMap f P ≫ tensorComplexMap g P = 0 := by
  ext1 i
  show MonoidalCategoryStruct.whiskerRight f (P.X i) ≫
    MonoidalCategoryStruct.whiskerRight g (P.X i) = 0
  rw [← MonoidalCategory.comp_whiskerRight, h, MonoidalPreadditive.zero_whiskerRight]

/-- `H_0(X ⊗ P) ≅ X ⊗ N` for a projective resolution `P` of `N`. -/
noncomputable def homologyZeroIso (X : ModuleCat.{0} R) {N : ModuleCat.{0} R}
    (P : ProjectiveResolution N) : (tensorComplex X P.complex).homology 0 ≅
      ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj X).obj N :=
  have := ChainComplex.isIso_homologyι₀ (tensorComplex X P.complex)
  asIso ((tensorComplex X P.complex).homologyι 0) ≪≫
    asIso (P.fromLeftDerivedZero' ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj X))

theorem homologyZeroIso_naturality {X Y : ModuleCat.{0} R} (f : X ⟶ Y) {N : ModuleCat.{0} R}
    (P : ProjectiveResolution N) :
    HomologicalComplex.homologyMap (tensorComplexMap f P.complex) 0 ≫ (homologyZeroIso Y P).hom =
      (homologyZeroIso X P).hom ≫
        ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).map f).app N := by
  have h : HomologicalComplex.opcyclesMap (tensorComplexMap f P.complex) 0 ≫
      P.fromLeftDerivedZero' ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj Y) =
      P.fromLeftDerivedZero' ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj X) ≫
        ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).map f).app N := by
    rw [← cancel_epi ((tensorComplex X P.complex).pOpcycles 0),
      HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ← Category.assoc, ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero']
    exact (((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).map f).naturality (P.π.f 0)).symm
  show _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  simp only [asIso_hom]
  rw [← Category.assoc, HomologicalComplex.homologyι_naturality, Category.assoc, Category.assoc]
  exact congrArg _ h

/-- The long exact sequence of Tor in low degree: for `0 → M₁ → M₂ → M₃ → 0` the cokernel of
`Tor_1(M₂, N) → Tor_1(M₃, N)` is the kernel of `M₁ ⊗ N → M₂ ⊗ N`. -/
theorem tor_coker_equiv {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (N : Type) [AddCommGroup N] [Module R N] :
    Nonempty ((Tor1 R M₃ N ⧸ LinearMap.range (tor1Map g N)) ≃ₗ[R]
      LinearMap.ker (LinearMap.rTensor N f)) := by
  obtain ⟨P⟩ := (HasProjectiveResolutions.out (ModuleCat.of R N)).out
  have hz : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0 := by
    ext x
    exact hfg.apply_apply_eq_zero x
  let S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
    ShortComplex.mk (tensorComplexMap (ModuleCat.ofHom f) P.complex)
      (tensorComplexMap (ModuleCat.ofHom g) P.complex) (tensorComplexMap_comp_zero _ _ hz _)
  have hS : S.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact S fun i => ?_
    have hP : Projective (P.complex.X i) := P.projective i
    have hP' : Module.Projective R (P.complex.X i) := (IsProjective.iff_projective _).mpr hP
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
      exact rTensor_exact (P.complex.X i) hfg hg
    · refine (ModuleCat.mono_iff_injective _).mpr ?_
      exact Module.Flat.rTensor_preserves_injective_linearMap (M := P.complex.X i) f hf
    · refine (ModuleCat.epi_iff_surjective _).mpr ?_
      exact LinearMap.rTensor_surjective (P.complex.X i) hg
  have e3 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₃ 1 0 (by simp))
  have e1 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₁ 1 0 (by simp))
  obtain ⟨k⟩ := coker_equiv_ker (HomologicalComplex.homologyMap S.g 1).hom
    (hS.δ 1 0 (by simp)).hom (HomologicalComplex.homologyMap S.f 0).hom e3 e1
  obtain ⟨k1⟩ := coker_congr (tor1Map g N) (HomologicalComplex.homologyMap S.g 1).hom
    (P.isoLeftDerivedObj ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj
      (ModuleCat.of R M₂)) 1).toLinearEquiv
    (P.isoLeftDerivedObj ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).obj
      (ModuleCat.of R M₃)) 1).toLinearEquiv (by
    intro a
    have h := ProjectiveResolution.leftDerived_app_eq
      ((MonoidalCategory.tensoringLeft (ModuleCat.{0} R)).map (ModuleCat.ofHom g)) P 1
    rw [← Category.assoc, Iso.eq_comp_inv] at h
    exact ConcreteCategory.congr_hom h a)
  obtain ⟨k2⟩ := ker_congr (HomologicalComplex.homologyMap S.f 0).hom (LinearMap.rTensor N f)
    (homologyZeroIso (ModuleCat.of R M₁) P).toLinearEquiv
    (homologyZeroIso (ModuleCat.of R M₂) P).toLinearEquiv (fun a =>
      ConcreteCategory.congr_hom (homologyZeroIso_naturality (ModuleCat.ofHom f) P) a)
  exact ⟨(k1.trans k).trans k2⟩

end LongExact

section Ideals

variable {R : Type} [CommRing R]

theorem mk_tmul_one_eq_zero_iff (H K : Ideal R) (r : R) :
    (Ideal.Quotient.mk K r) ⊗ₜ[R] (1 : R ⧸ H) = 0 ↔ r ∈ K ⊔ H := by
  constructor
  · intro h
    let m : (R ⧸ K) ⊗[R] (R ⧸ H) →ₗ[R] R ⧸ (K ⊔ H) :=
      TensorProduct.lift ((LinearMap.mul R (R ⧸ (K ⊔ H))).compl₁₂
        (Ideal.Quotient.factorₐ R (le_sup_left : K ≤ K ⊔ H)).toLinearMap
        (Ideal.Quotient.factorₐ R (le_sup_right : H ≤ K ⊔ H)).toLinearMap)
    have h1 := congrArg m h
    rw [map_zero] at h1
    have h2 : m ((Ideal.Quotient.mk K r) ⊗ₜ[R] (1 : R ⧸ H)) =
        Ideal.Quotient.mk (K ⊔ H) r * Ideal.Quotient.mk (K ⊔ H) 1 := rfl
    rw [h2, map_one, mul_one] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro h
    obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.mp h
    have h1 : Ideal.Quotient.mk K s = s • (1 : R ⧸ K) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    have h2 : s • (1 : R ⧸ H) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hk, zero_add, h1, TensorProduct.smul_tmul, h2,
      TensorProduct.tmul_zero]

theorem exists_mk_tmul_one (H K : Ideal R) (t : (R ⧸ K) ⊗[R] (R ⧸ H)) :
    ∃ r : R, (Ideal.Quotient.mk K r) ⊗ₜ[R] (1 : R ⧸ H) = t := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · exact ⟨0, by rw [map_zero, TensorProduct.zero_tmul]⟩
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨b * a, ?_⟩
    have h1 : Ideal.Quotient.mk K (b * a) = b • Ideal.Quotient.mk K a := by
      rw [Algebra.smul_def, map_mul]
      rfl
    have h2 : b • (1 : R ⧸ H) = Ideal.Quotient.mk H b := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [h1, TensorProduct.smul_tmul, h2]
  · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [map_add, TensorProduct.add_tmul]⟩

/-- `R/(I ∩ J) → R/I ⊕ R/J`. -/
noncomputable def idealDiag (I J : Ideal R) : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
  (Ideal.Quotient.factorₐ R (inf_le_left : I ⊓ J ≤ I)).toLinearMap.prod
    (Ideal.Quotient.factorₐ R (inf_le_right : I ⊓ J ≤ J)).toLinearMap

theorem idealDiag_injective (I J : Ideal R) : Function.Injective (idealDiag I J) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk I r = 0 := congrArg Prod.fst hx
  have h2 : Ideal.Quotient.mk J r = 0 := congrArg Prod.snd hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ⟨Ideal.Quotient.eq_zero_iff_mem.mp h1, Ideal.Quotient.eq_zero_iff_mem.mp h2⟩

theorem idealDiff_mk (I J : Ideal R) (a b : R) :
    idealDiff I J (Ideal.Quotient.mk I a, Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (I ⊔ J) (a - b) := by
  rw [map_sub]
  rfl

theorem idealDiff_surjective (I J : Ideal R) : Function.Surjective (idealDiff I J) := by
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨(Ideal.Quotient.mk I r, Ideal.Quotient.mk J 0), ?_⟩
  rw [idealDiff_mk, sub_zero]

theorem ideal_exact (I J : Ideal R) : Function.Exact (idealDiag I J) (idealDiff I J) := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [idealDiff_mk, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp h
    refine ⟨Ideal.Quotient.mk (I ⊓ J) (a - i), ?_⟩
    refine Prod.ext ?_ ?_
    · show Ideal.Quotient.mk I (a - i) = Ideal.Quotient.mk I a
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hi, sub_zero]
    · show Ideal.Quotient.mk J (a - i) = Ideal.Quotient.mk J b
      rw [Ideal.Quotient.eq]
      have : a - i - b = j := by linear_combination -hij
      rwa [this]
  · rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk I r = Ideal.Quotient.mk I a := congrArg Prod.fst hx
    have h2 : Ideal.Quotient.mk J r = Ideal.Quotient.mk J b := congrArg Prod.snd hx
    rw [Ideal.Quotient.eq] at h1 h2
    have : a - b = -(r - a) + (r - b) := by ring
    rw [this]
    exact Submodule.add_mem_sup (I.neg_mem h1) h2

theorem diag_tmul_eq_zero_iff (H I J : Ideal R) (r : R) :
    LinearMap.rTensor (R ⧸ H) (idealDiag I J) ((Ideal.Quotient.mk (I ⊓ J) r) ⊗ₜ[R] (1 : R ⧸ H)) =
      0 ↔ r ∈ (I ⊔ H) ⊓ (J ⊔ H) := by
  rw [LinearMap.rTensor_tmul]
  have hval : idealDiag I J (Ideal.Quotient.mk (I ⊓ J) r) =
      (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r) := rfl
  rw [hval]
  constructor
  · intro h
    have h1 := congrArg (LinearMap.rTensor (R ⧸ H) (LinearMap.fst R (R ⧸ I) (R ⧸ J))) h
    have h2 := congrArg (LinearMap.rTensor (R ⧸ H) (LinearMap.snd R (R ⧸ I) (R ⧸ J))) h
    rw [LinearMap.rTensor_tmul, map_zero] at h1 h2
    exact ⟨(mk_tmul_one_eq_zero_iff H I r).mp h1, (mk_tmul_one_eq_zero_iff H J r).mp h2⟩
  · rintro ⟨h1, h2⟩
    have k1 := congrArg (LinearMap.rTensor (R ⧸ H) (LinearMap.inl R (R ⧸ I) (R ⧸ J)))
      ((mk_tmul_one_eq_zero_iff H I r).mpr h1)
    have k2 := congrArg (LinearMap.rTensor (R ⧸ H) (LinearMap.inr R (R ⧸ I) (R ⧸ J)))
      ((mk_tmul_one_eq_zero_iff H J r).mpr h2)
    rw [LinearMap.rTensor_tmul, map_zero] at k1 k2
    have hs : (Ideal.Quotient.mk I r, Ideal.Quotient.mk J r) =
        LinearMap.inl R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk I r) +
          LinearMap.inr R (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk J r) := by
      simp
    rw [hs, TensorProduct.add_tmul, k1, k2, add_zero]

/-- The left side of 6.5 is the kernel of `R/(I ∩ J) ⊗ R/H → (R/I ⊕ R/J) ⊗ R/H`. -/
theorem defect_equiv_ker (H I J : Ideal R) :
    Nonempty ((↥((I ⊔ H) ⊓ (J ⊔ H)) ⧸ ((I ⊓ J) ⊔ H).submoduleOf ((I ⊔ H) ⊓ (J ⊔ H))) ≃ₗ[R]
      LinearMap.ker (LinearMap.rTensor (R ⧸ H) (idealDiag I J))) := by
  exact quotient_equiv_ker (((TensorProduct.mk R (R ⧸ (I ⊓ J)) (R ⧸ H)).flip 1).comp
    (Ideal.Quotient.mkₐ R (I ⊓ J)).toLinearMap) _ (exists_mk_tmul_one H (I ⊓ J))
    (mk_tmul_one_eq_zero_iff H (I ⊓ J)) (diag_tmul_eq_zero_iff H I J)

/-- **6.5.** -/
theorem defect_equiv_tor_coker (H I J : Ideal R) :
    Nonempty ((↥((I ⊔ H) ⊓ (J ⊔ H)) ⧸ ((I ⊓ J) ⊔ H).submoduleOf ((I ⊔ H) ⊓ (J ⊔ H))) ≃ₗ[R]
      (Tor1 R (R ⧸ (I ⊔ J)) (R ⧸ H) ⧸ LinearMap.range (tor1Map (idealDiff I J) (R ⧸ H)))) := by
  obtain ⟨a⟩ := defect_equiv_ker H I J
  obtain ⟨b⟩ := tor_coker_equiv (idealDiag I J) (idealDiff I J) (idealDiag_injective I J)
    (ideal_exact I J) (idealDiff_surjective I J) (R ⧸ H)
  exact ⟨a.trans b.symm⟩

end Ideals

end Nightfall.RealCond
