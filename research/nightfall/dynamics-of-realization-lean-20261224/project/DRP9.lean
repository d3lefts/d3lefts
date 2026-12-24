import DRS9

/-! # Sections 9.1, 9.2: proofs -/

open scoped TensorProduct Matrix

namespace Nightfall.Realization

section Lift
variable {K Z C D : Type} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup C] [Module K C]
  [AddCommGroup D] [Module K D]

theorem lift_of_surj (c : Z →ₗ[K] C) (hc : Function.Surjective c) (d : Z →ₗ[K] D)
    (h : LinearMap.ker c ≤ LinearMap.ker d) : ∃ g : C →ₗ[K] D, ∀ z, g (c z) = d z := by
  refine ⟨((LinearMap.ker c).liftQ d h).comp (c.quotKerEquivOfSurjective hc).symm.toLinearMap,
    fun z => ?_⟩
  have : (c.quotKerEquivOfSurjective hc).symm (c z) = (LinearMap.ker c).mkQ z := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  show (LinearMap.ker c).liftQ d h ((c.quotKerEquivOfSurjective hc).symm (c z)) = d z
  rw [this]; rfl

theorem four_exact {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K Z]
    [FiniteDimensional K C] [FiniteDimensional K D] (i : Z →ₗ[K] C) (f : C →ₗ[K] D)
    (g : D →ₗ[K] E) (h1 : Function.Injective i) (h2 : Function.Exact i f)
    (h3 : Function.Exact f g) (h4 : Function.Surjective g) :
    (Module.finrank K D : ℤ) = Module.finrank K C - Module.finrank K Z + Module.finrank K E := by
  have a1 := LinearMap.finrank_range_of_inj h1
  have a2 := f.finrank_range_add_finrank_ker
  have a3 := g.finrank_range_add_finrank_ker
  have a4 : LinearMap.range g = ⊤ := LinearMap.range_eq_top.2 h4
  rw [h2.linearMap_ker_eq, a1] at a2
  rw [h3.linearMap_ker_eq, a4, finrank_top] at a3
  omega

end Lift

theorem sub_mk_eq {K V : Type} [Field K] [AddCommGroup V] [Module K V] {I R : Submodule K V}
    {x y : V} (hx : x ∈ I) (hy : y ∈ I) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : ↥I ⧸ R.submoduleOf I) = Submodule.Quotient.mk ⟨y, hy⟩ ↔
      x - y ∈ R := by
  rw [Submodule.Quotient.eq]; rfl

theorem sub_mk_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V] {I R : Submodule K V}
    {x : V} (hx : x ∈ I) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : ↥I ⧸ R.submoduleOf I) = 0 ↔ x ∈ R := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem sub_mk_surj {K V : Type} [Field K] [AddCommGroup V] [Module K V] {I R : Submodule K V}
    (y : ↥I ⧸ R.submoduleOf I) : ∃ x, ∃ hx : x ∈ I, Submodule.Quotient.mk ⟨x, hx⟩ = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, hx, rfl⟩

theorem obstruction_transport {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (T : V →ₗ[K] W) (P Q R : Submodule K V) (hRP : R ≤ P)
    (hRQ : R ≤ Q) :
    let N := LinearMap.ker T
    let D := (N ⊓ P) ⊔ (N ⊓ Q)
    ∃ (ι : (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) →ₗ[K] Ob P Q R)
      (f : Ob P Q R →ₗ[K] Ob (P.map T) (Q.map T) (R.map T))
      (g : Ob (P.map T) (Q.map T) (R.map T) →ₗ[K] (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q)))),
      (∀ n (h : n ∈ N ⊓ (P ⊓ Q)), ι (Submodule.Quotient.mk ⟨n, h⟩) =
        Submodule.Quotient.mk ⟨n, h.2⟩) ∧
      (∀ i (h : i ∈ P ⊓ Q) (h' : T i ∈ P.map T ⊓ Q.map T), f (Submodule.Quotient.mk ⟨i, h⟩) =
        Submodule.Quotient.mk ⟨T i, h'⟩) ∧
      (∀ p ∈ P, ∀ q ∈ Q, T p = T q → ∀ (h : T p ∈ P.map T ⊓ Q.map T) (h' : p - q ∈ N ⊓ (P ⊔ Q)),
        g (Submodule.Quotient.mk ⟨T p, h⟩) = Submodule.Quotient.mk ⟨p - q, h'⟩) ∧
      Function.Injective ι ∧ Function.Exact ι f ∧ Function.Exact f g ∧ Function.Surjective g := by
  intro N D
  -- the first map
  let ι : (↥(N ⊓ (P ⊓ Q)) ⧸ (N ⊓ R).submoduleOf (N ⊓ (P ⊓ Q))) →ₗ[K] Ob P Q R :=
    Submodule.mapQ _ _ (Submodule.inclusion inf_le_right) (by
      rintro ⟨x, hx⟩ h
      exact h.2)
  -- the second map
  have hmap : ∀ x ∈ P ⊓ Q, T x ∈ P.map T ⊓ Q.map T := fun x hx =>
    ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  let f : Ob P Q R →ₗ[K] Ob (P.map T) (Q.map T) (R.map T) :=
    Submodule.mapQ _ _ (T.restrict hmap) (by
      rintro ⟨x, hx⟩ h
      exact ⟨x, h, rfl⟩)
  -- pairs with equal images
  let Z : Submodule K (P × Q) :=
    LinearMap.ker ((T.comp P.subtype).comp (LinearMap.fst K P Q) -
      (T.comp Q.subtype).comp (LinearMap.snd K P Q))
  have hZ : ∀ z : Z, T (z.1.1 : V) = T (z.1.2 : V) := fun z => sub_eq_zero.1 z.2
  let a : Z →ₗ[K] ↥(P.map T ⊓ Q.map T) :=
    LinearMap.codRestrict _ ((T.comp P.subtype).comp ((LinearMap.fst K P Q).comp Z.subtype))
      fun z => ⟨⟨_, z.1.1.2, rfl⟩, ⟨_, z.1.2.2, (hZ z).symm⟩⟩
  let c : Z →ₗ[K] Ob (P.map T) (Q.map T) (R.map T) := (Submodule.mkQ _).comp a
  have hc : Function.Surjective c := by
    intro y
    obtain ⟨x, ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩, rfl⟩ := sub_mk_surj y
    refine ⟨⟨(⟨p, hp⟩, ⟨q, hq⟩), ?_⟩, ?_⟩
    · show T p - T q = 0
      rw [hpx, hqx, sub_self]
    · show Submodule.Quotient.mk _ = _
      congr 1
      exact Subtype.ext hpx
  let b : Z →ₗ[K] ↥(N ⊓ (P ⊔ Q)) :=
    LinearMap.codRestrict _ ((P.subtype.comp (LinearMap.fst K P Q) -
      Q.subtype.comp (LinearMap.snd K P Q)).comp Z.subtype) fun z => by
        refine ⟨?_, ?_⟩
        · show T ((z.1.1 : V) - z.1.2) = 0
          rw [map_sub, hZ, sub_self]
        · exact Submodule.sub_mem _ (Submodule.mem_sup_left z.1.1.2)
            (Submodule.mem_sup_right z.1.2.2)
  let d : Z →ₗ[K] (↥(N ⊓ (P ⊔ Q)) ⧸ D.submoduleOf (N ⊓ (P ⊔ Q))) := (Submodule.mkQ _).comp b
  have hker : LinearMap.ker c ≤ LinearMap.ker d := by
    intro z hz
    have h1 : T (z.1.1 : V) ∈ R.map T := (sub_mk_zero (R := R.map T) (a z).2).1 hz
    obtain ⟨r, hr, hrz⟩ := h1
    refine (sub_mk_zero (R := D) (b z).2).2 ?_
    show (z.1.1 : V) - z.1.2 ∈ D
    have e : (z.1.1 : V) - z.1.2 = (z.1.1 - r) + -(z.1.2 - r) := by abel
    rw [e]
    refine D.add_mem (Submodule.mem_sup_left ⟨?_, P.sub_mem z.1.1.2 (hRP hr)⟩)
      (D.neg_mem (Submodule.mem_sup_right ⟨?_, Q.sub_mem z.1.2.2 (hRQ hr)⟩))
    · show T _ = 0
      rw [map_sub, hrz, sub_self]
    · show T _ = 0
      rw [map_sub, hrz, hZ, sub_self]
  obtain ⟨g, hg⟩ := lift_of_surj c hc d hker
  have hgf : ∀ p ∈ P, ∀ q ∈ Q, T p = T q → ∀ (h : T p ∈ P.map T ⊓ Q.map T)
      (h' : p - q ∈ N ⊓ (P ⊔ Q)),
      g (Submodule.Quotient.mk ⟨T p, h⟩) = Submodule.Quotient.mk ⟨p - q, h'⟩ := by
    intro p hp q hq hpq h h'
    exact hg ⟨(⟨p, hp⟩, ⟨q, hq⟩), sub_eq_zero.2 hpq⟩
  have hfm : ∀ i (h : i ∈ P ⊓ Q) (h' : T i ∈ P.map T ⊓ Q.map T),
      f (Submodule.Quotient.mk ⟨i, h⟩) = Submodule.Quotient.mk ⟨T i, h'⟩ := fun _ _ _ => rfl
  have hιm : ∀ n (h : n ∈ N ⊓ (P ⊓ Q)), ι (Submodule.Quotient.mk ⟨n, h⟩) =
      Submodule.Quotient.mk ⟨n, h.2⟩ := fun _ _ => rfl
  refine ⟨ι, f, g, hιm, hfm, hgf, ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
    rw [hιm, sub_mk_zero] at hy
    exact (sub_mk_zero hx).2 ⟨hx.1, hy⟩
  · intro y
    obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
    rw [hfm x hx (hmap x hx), sub_mk_zero]
    constructor
    · rintro ⟨r, hr, hrx⟩
      have hn : x - r ∈ N ⊓ (P ⊓ Q) := by
        refine ⟨?_, (P ⊓ Q).sub_mem hx ⟨hRP hr, hRQ hr⟩⟩
        show T _ = 0
        rw [map_sub, hrx, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨x - r, hn⟩, ?_⟩
      rw [hιm, sub_mk_eq]
      simpa using hr
    · rintro ⟨z, hz⟩
      obtain ⟨n, hn, rfl⟩ := sub_mk_surj z
      rw [hιm, sub_mk_eq] at hz
      refine ⟨-(n - x), R.neg_mem hz, ?_⟩
      have : T n = 0 := hn.1
      rw [map_neg, map_sub, this, zero_sub, neg_neg]
  · intro y
    obtain ⟨x, hx, rfl⟩ := sub_mk_surj y
    obtain ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩ := id hx
    subst hpx
    have h' : p - q ∈ N ⊓ (P ⊔ Q) := by
      refine ⟨?_, Submodule.sub_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hq)⟩
      show T _ = 0
      rw [map_sub, hqx, sub_self]
    rw [hgf p hp q hq hqx.symm hx h', sub_mk_zero]
    constructor
    · intro hD
      obtain ⟨n₁, h1, n₂, h2, hs⟩ := Submodule.mem_sup.1 hD
      have hi : p - n₁ ∈ P ⊓ Q := by
        refine ⟨P.sub_mem hp h1.2, ?_⟩
        have : p - n₁ = q + n₂ := by
          rw [sub_eq_iff_eq_add, add_assoc, add_comm n₂, hs]; abel
        rw [this]
        exact Q.add_mem hq h2.2
      refine ⟨Submodule.Quotient.mk ⟨p - n₁, hi⟩, ?_⟩
      rw [hfm _ hi (hmap _ hi), sub_mk_eq]
      have : T n₁ = 0 := h1.1
      rw [map_sub, this, sub_zero, sub_self]
      exact Submodule.zero_mem _
    · rintro ⟨z, hz⟩
      obtain ⟨i, hi, rfl⟩ := sub_mk_surj z
      have h0 : i - i ∈ N ⊓ (P ⊔ Q) := by rw [sub_self]; exact Submodule.zero_mem _
      have h1 := hgf i hi.1 i hi.2 rfl (hmap i hi) h0
      rw [← hfm i hi (hmap i hi), hz, hgf p hp q hq hqx.symm hx h', sub_mk_eq, sub_self,
        sub_zero] at h1
      exact h1
  · intro y
    obtain ⟨n, hn, rfl⟩ := sub_mk_surj y
    obtain ⟨p, hp, q, hq, hs⟩ := Submodule.mem_sup.1 hn.2
    have hT : T p = T (-q) := by
      have : T n = 0 := hn.1
      rw [← hs, map_add] at this
      rw [map_neg]; exact eq_neg_of_add_eq_zero_left this
    have h : T p ∈ P.map T ⊓ Q.map T := ⟨⟨p, hp, rfl⟩, ⟨-q, Q.neg_mem hq, hT.symm⟩⟩
    have h' : p - -q ∈ N ⊓ (P ⊔ Q) := by rw [sub_neg_eq_add, hs]; exact hn
    refine ⟨Submodule.Quotient.mk ⟨T p, h⟩, ?_⟩
    rw [hgf p hp (-q) (Q.neg_mem hq) hT h h', sub_mk_eq, sub_neg_eq_add, hs, sub_self]
    exact Submodule.zero_mem _

theorem proof_9_1 : claim_9_1 := by
  intro K X V W _ _ _ _ _ φ A B T P Q R N D
  obtain ⟨ι, f, g, h1, h2, h3, h4, h5, h6, h7⟩ := obstruction_transport T P Q R
    (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
    (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  refine ⟨ι, f, g, h1, h2, h3, h4, h5, h6, h7, fun hV => ?_⟩
  have : FiniteDimensional K ↥(P.map T ⊓ Q.map T) :=
    Submodule.finiteDimensional_of_le (inf_le_left : P.map T ⊓ Q.map T ≤ P.map T)
  exact four_exact ι f g h4 h5 h6 h7

/-! ### Proposition 9.2 -/

section Tensor
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The image of `U ⊗ Y` in `V ⊗ W`. -/
noncomputable def tp (U : Submodule K V) (Y : Submodule K W) : Submodule K (V ⊗[K] W) :=
  LinearMap.range (TensorProduct.map U.subtype Y.subtype)

theorem map_eq_comp (U : Submodule K V) (Y : Submodule K W) :
    TensorProduct.map U.subtype Y.subtype =
      (LinearMap.rTensor W U.subtype).comp (LinearMap.lTensor U Y.subtype) := by
  ext; rfl

theorem exact_mkQ (U : Submodule K V) : Function.Exact U.subtype U.mkQ := by
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩

theorem map_inj (U : Submodule K V) (Y : Submodule K W) :
    Function.Injective (TensorProduct.map U.subtype Y.subtype) := by
  rw [map_eq_comp]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ U.injective_subtype).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ Y.injective_subtype)

theorem mem_tp_iff {U : Submodule K V} {Y : Submodule K W} {x : V ⊗[K] W} :
    x ∈ tp U Y ↔ LinearMap.rTensor W U.mkQ x = 0 ∧ LinearMap.lTensor V Y.mkQ x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    constructor
    · rw [map_eq_comp]
      exact ((rTensor_exact W (exact_mkQ U) U.mkQ_surjective) _).2 ⟨_, rfl⟩
    · have e : TensorProduct.map U.subtype Y.subtype =
          (LinearMap.lTensor V Y.subtype).comp (LinearMap.rTensor Y U.subtype) := by ext; rfl
      rw [e]
      exact ((lTensor_exact V (exact_mkQ Y) Y.mkQ_surjective) _).2 ⟨_, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := ((rTensor_exact W (exact_mkQ U) U.mkQ_surjective) _).1 h1
    have e : (LinearMap.lTensor V Y.mkQ).comp (LinearMap.rTensor W U.subtype) =
        (LinearMap.rTensor (W ⧸ Y) U.subtype).comp (LinearMap.lTensor U Y.mkQ) := by ext; rfl
    have h3 : LinearMap.rTensor (W ⧸ Y) U.subtype (LinearMap.lTensor U Y.mkQ z) = 0 := by
      rw [← LinearMap.comp_apply, ← e]; exact h2
    have h4 : LinearMap.lTensor U Y.mkQ z = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := W ⧸ Y) _ U.injective_subtype
        (by rw [h3, map_zero])
    obtain ⟨w, rfl⟩ := ((lTensor_exact U (exact_mkQ Y) Y.mkQ_surjective) _).1 h4
    exact ⟨w, by rw [map_eq_comp]; rfl⟩

theorem rT_inf {U₁ U₂ : Submodule K V} (x : V ⊗[K] W) :
    LinearMap.rTensor W (U₁ ⊓ U₂).mkQ x = 0 ↔
      LinearMap.rTensor W U₁.mkQ x = 0 ∧ LinearMap.rTensor W U₂.mkQ x = 0 := by
  let δ : (V ⧸ (U₁ ⊓ U₂)) →ₗ[K] (V ⧸ U₁) × (V ⧸ U₂) :=
    (U₁ ⊓ U₂).liftQ (U₁.mkQ.prod U₂.mkQ) (by
      rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ])
  have hδ : Function.Injective δ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
    have hy : (U₁.mkQ v, U₂.mkQ v) = 0 := hy
    rw [Prod.mk_eq_zero] at hy
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨(Submodule.Quotient.mk_eq_zero _).1 hy.1, (Submodule.Quotient.mk_eq_zero _).1 hy.2⟩
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := W) _ hδ
  have e1 : U₁.mkQ = (LinearMap.fst K (V ⧸ U₁) (V ⧸ U₂)).comp (δ.comp (U₁ ⊓ U₂).mkQ) := by
    ext; rfl
  have e2 : U₂.mkQ = (LinearMap.snd K (V ⧸ U₁) (V ⧸ U₂)).comp (δ.comp (U₁ ⊓ U₂).mkQ) := by
    ext; rfl
  have e3 : δ.comp (U₁ ⊓ U₂).mkQ = (LinearMap.inl K (V ⧸ U₁) (V ⧸ U₂)).comp U₁.mkQ +
      (LinearMap.inr K (V ⧸ U₁) (V ⧸ U₂)).comp U₂.mkQ := by
    refine LinearMap.ext fun v => ?_
    show (U₁.mkQ v, U₂.mkQ v) = (U₁.mkQ v, 0) + (0, U₂.mkQ v)
    simp
  constructor
  · intro h
    rw [e1, e2]
    simp only [LinearMap.rTensor_comp, LinearMap.comp_apply, h, map_zero, and_self]
  · rintro ⟨h1, h2⟩
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e3, LinearMap.rTensor_add,
      LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, h1, h2, map_zero, map_zero, add_zero]

theorem lT_inf {Y₁ Y₂ : Submodule K W} (x : V ⊗[K] W) :
    LinearMap.lTensor V (Y₁ ⊓ Y₂).mkQ x = 0 ↔
      LinearMap.lTensor V Y₁.mkQ x = 0 ∧ LinearMap.lTensor V Y₂.mkQ x = 0 := by
  have key : ∀ Y : Submodule K W, LinearMap.lTensor V Y.mkQ x = 0 ↔
      LinearMap.rTensor V Y.mkQ (TensorProduct.comm K V W x) = 0 := by
    intro Y
    have e : (LinearMap.rTensor V Y.mkQ).comp (TensorProduct.comm K V W).toLinearMap =
        (TensorProduct.comm K V (W ⧸ Y)).toLinearMap.comp (LinearMap.lTensor V Y.mkQ) := by
      ext; rfl
    have e' := LinearMap.congr_fun e x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e'
    rw [e', LinearEquiv.map_eq_zero_iff]
  rw [key, key, key, rT_inf]

theorem tp_inf (U₁ U₂ : Submodule K V) (Y₁ Y₂ : Submodule K W) :
    tp U₁ Y₁ ⊓ tp U₂ Y₂ = tp (U₁ ⊓ U₂) (Y₁ ⊓ Y₂) := by
  ext x
  rw [Submodule.mem_inf, mem_tp_iff, mem_tp_iff, mem_tp_iff, rT_inf, lT_inf]
  tauto

theorem span_prod {X Y : Type} (φ : X → V) (ψ : Y → W) (A : Set X) (B : Set Y) :
    Submodule.span K ((fun x : X × Y => φ x.1 ⊗ₜ[K] ψ x.2) '' (A ×ˢ B)) =
      tp (Submodule.span K (φ '' A)) (Submodule.span K (ψ '' B)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨φ a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ ⊗ₜ
      ⟨ψ b, Submodule.subset_span ⟨b, hb, rfl⟩⟩, rfl⟩
  · have h : Submodule.span K ((fun x : X × Y => φ x.1 ⊗ₜ[K] ψ x.2) '' (A ×ˢ B)) =
        Submodule.map₂ (TensorProduct.mk K V W) (Submodule.span K (φ '' A))
          (Submodule.span K (ψ '' B)) := by
      rw [Submodule.map₂_span_span]
      congr 1
      ext z
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨φ a, ⟨a, ha, rfl⟩, ψ b, ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    rw [h]
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul u y => exact Submodule.apply_mem_map₂ _ u.2 y.2
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end Tensor

/-- The exact sequence of Proposition 9.2 for subspaces. -/
theorem product_transport {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (P₁ Q₁ R₁ : Submodule K V) (P₂ Q₂ R₂ : Submodule K W) (h1 : R₁ ≤ P₁ ⊓ Q₁)
    (h2 : R₂ ≤ P₂ ⊓ Q₂) (P Q R : Submodule K (V ⊗[K] W)) (hP : P = tp P₁ P₂) (hQ : Q = tp Q₁ Q₂)
    (hR : R = tp R₁ R₂) :
    ∃ (ι : ↥R₁ ⊗[K] Ob P₂ Q₂ R₂ →ₗ[K] Ob P Q R)
      (θ : Ob P Q R →ₗ[K] Ob P₁ Q₁ R₁ ⊗[K] ↥(P₂ ⊓ Q₂)),
      (∀ (r : R₁) (i : ↥(P₂ ⊓ Q₂)) (h : (r : V) ⊗ₜ[K] (i : W) ∈ P ⊓ Q),
        ι (r ⊗ₜ Submodule.Quotient.mk i) = Submodule.Quotient.mk ⟨_, h⟩) ∧
      (∀ (i₁ : ↥(P₁ ⊓ Q₁)) (i₂ : ↥(P₂ ⊓ Q₂)) (h : (i₁ : V) ⊗ₜ[K] (i₂ : W) ∈ P ⊓ Q),
        θ (Submodule.Quotient.mk ⟨_, h⟩) = Submodule.Quotient.mk i₁ ⊗ₜ i₂) ∧
      Function.Injective ι ∧ Function.Exact ι θ ∧ Function.Surjective θ := by
  subst hP hQ hR
  set I₁ := P₁ ⊓ Q₁ with hI₁
  set I₂ := P₂ ⊓ Q₂ with hI₂
  have hI : tp P₁ P₂ ⊓ tp Q₁ Q₂ = tp I₁ I₂ := tp_inf _ _ _ _
  let μ := TensorProduct.map I₁.subtype I₂.subtype
  -- the identification of `I₁ ⊗ I₂` with the intersection
  let e₀ : ↥I₁ ⊗[K] ↥I₂ →ₗ[K] ↥(tp P₁ P₂ ⊓ tp Q₁ Q₂) :=
    LinearMap.codRestrict _ μ fun z => by rw [hI]; exact ⟨z, rfl⟩
  have he₀ : Function.Bijective e₀ := by
    constructor
    · intro a b hab
      exact map_inj I₁ I₂ (congrArg Subtype.val hab)
    · rintro ⟨x, hx⟩
      have hx' := hx
      rw [hI] at hx'
      obtain ⟨z, hz⟩ := hx'
      exact ⟨z, Subtype.ext hz⟩
  let e := LinearEquiv.ofBijective e₀ he₀
  let q : ↥(tp P₁ P₂ ⊓ tp Q₁ Q₂) →ₗ[K] Ob (tp P₁ P₂) (tp Q₁ Q₂) (tp R₁ R₂) := Submodule.mkQ _
  let j₁ : ↥R₁ →ₗ[K] ↥I₁ := Submodule.inclusion h1
  let j₂ : ↥R₂ →ₗ[K] ↥I₂ := Submodule.inclusion h2
  let m₁ : ↥I₁ →ₗ[K] Ob P₁ Q₁ R₁ := Submodule.mkQ _
  let m₂ : ↥I₂ →ₗ[K] Ob P₂ Q₂ R₂ := Submodule.mkQ _
  have hj₁ : Function.Injective j₁ := Submodule.inclusion_injective h1
  have ex₁ : Function.Exact j₁ m₁ := by
    intro x
    show Submodule.Quotient.mk x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x.1, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  have ex₂ : Function.Exact j₂ m₂ := by
    intro x
    show Submodule.Quotient.mk x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x.1, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  have hm₁ : Function.Surjective m₁ := Submodule.mkQ_surjective _
  have hm₂ : Function.Surjective m₂ := Submodule.mkQ_surjective _
  -- which elements of `I₁ ⊗ I₂` lie in `R₁₂`
  have hqe : ∀ x, q (e x) = 0 ↔ ∃ w, x = LinearMap.rTensor ↥I₂ j₁ (LinearMap.lTensor ↥R₁ j₂ w) := by
    intro x
    have hcomp : ∀ w, μ (LinearMap.rTensor ↥I₂ j₁ (LinearMap.lTensor ↥R₁ j₂ w)) =
        TensorProduct.map R₁.subtype R₂.subtype w := by
      intro w
      have : (μ.comp (LinearMap.rTensor ↥I₂ j₁)).comp (LinearMap.lTensor ↥R₁ j₂) =
          TensorProduct.map R₁.subtype R₂.subtype := by ext; rfl
      exact LinearMap.congr_fun this w
    show Submodule.Quotient.mk (e x) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, map_inj I₁ I₂ ?_⟩
      exact (hcomp w).symm ▸ hw.symm
    · rintro ⟨w, rfl⟩
      exact ⟨w, (hcomp w).symm⟩
  -- the maps
  let d : ↥R₁ ⊗[K] ↥I₂ →ₗ[K] Ob (tp P₁ P₂) (tp Q₁ Q₂) (tp R₁ R₂) :=
    q.comp (e.toLinearMap.comp (LinearMap.rTensor ↥I₂ j₁))
  have hcs : Function.Surjective (LinearMap.lTensor ↥R₁ m₂) := LinearMap.lTensor_surjective _ hm₂
  have hle : LinearMap.ker (LinearMap.lTensor ↥R₁ m₂) ≤ LinearMap.ker d := by
    intro z hz
    obtain ⟨w, rfl⟩ := ((lTensor_exact ↥R₁ ex₂ hm₂) z).1 hz
    exact (hqe _).2 ⟨w, rfl⟩
  obtain ⟨ι, hι⟩ := lift_of_surj _ hcs d hle
  let c' : ↥I₁ ⊗[K] ↥I₂ →ₗ[K] Ob (tp P₁ P₂) (tp Q₁ Q₂) (tp R₁ R₂) := q.comp e.toLinearMap
  have hc' : Function.Surjective c' := (Submodule.mkQ_surjective _).comp e.surjective
  have hle' : LinearMap.ker c' ≤ LinearMap.ker (LinearMap.rTensor ↥I₂ m₁) := by
    intro x hx
    obtain ⟨w, rfl⟩ := (hqe x).1 hx
    exact ((rTensor_exact ↥I₂ ex₁ hm₁) _).2 ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ := lift_of_surj c' hc' _ hle'
  refine ⟨ι, θ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r i h
    exact hι (r ⊗ₜ i)
  · intro i₁ i₂ h
    exact hθ (i₁ ⊗ₜ i₂)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z, rfl⟩ := hcs y
    rw [hι] at hy
    obtain ⟨w, hw⟩ := (hqe _).1 hy
    have hz : z = LinearMap.lTensor ↥R₁ j₂ w :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := ↥I₂) _ hj₁ hw
    rw [hz]
    exact ((lTensor_exact ↥R₁ ex₂ hm₂) _).2 ⟨w, rfl⟩
  · intro y
    obtain ⟨x, rfl⟩ := hc' y
    rw [hθ, (rTensor_exact ↥I₂ ex₁ hm₁) x]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨LinearMap.lTensor ↥R₁ m₂ z, hι z⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hcs y
      rw [hι] at hy
      have h0 : q (e (x - LinearMap.rTensor ↥I₂ j₁ z)) = 0 := by
        rw [map_sub, map_sub, sub_eq_zero]; exact hy.symm
      obtain ⟨w, hw⟩ := (hqe _).1 h0
      refine ⟨z + LinearMap.lTensor ↥R₁ j₂ w, ?_⟩
      rw [map_add, ← hw]; abel
  · intro y
    obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective ↥I₂ hm₁ y
    exact ⟨c' x, hθ x⟩

theorem proof_9_2 : claim_9_2 := by
  intro K X₁ X₂ V₁ V₂ _ _ _ _ _ φ₁ φ₂ A₁ B₁ A₂ B₂ φ₁₂ P₁ Q₁ R₁ P₂ Q₂ R₂ P₁₂ Q₁₂ R₁₂
  have hle : ∀ {X V : Type} [AddCommGroup V] [Module K V] (φ : X → V) (A B : Set X),
      Submodule.span K (φ '' (A ∩ B)) ≤ Submodule.span K (φ '' A) ⊓ Submodule.span K (φ '' B) :=
    fun φ A B => le_inf (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  refine product_transport P₁ Q₁ R₁ P₂ Q₂ R₂ (hle _ _ _) (hle _ _ _) P₁₂ Q₁₂ R₁₂
    (span_prod _ _ _ _) (span_prod _ _ _ _) ?_
  show Submodule.span K (φ₁₂ '' ((A₁ ×ˢ A₂) ∩ (B₁ ×ˢ B₂))) = _
  rw [Set.prod_inter_prod]
  exact span_prod _ _ _ _

/-! ### Proposition 9.3 -/

theorem coneOf_mono {X V : Type} [AddCommGroup V] [Module ℝ V] (φ : X → V) {A B : Set X}
    (h : A ⊆ B) : coneOf φ A ≤ coneOf φ B := Submodule.span_mono (Set.image_mono h)

theorem exposing {X V : Type} [AddCommGroup V] [Module ℝ V] (φ : X → V) (A B : Set X)
    (ℓ : V → ℝ) (S : Submodule ℝ V) (hS : ∀ b, φ b ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, ℓ (x + y) = ℓ x + ℓ y) (hsm : ∀ (c : ℝ), ∀ x ∈ S, ℓ (c • x) = c * ℓ x)
    (h0 : ∀ a ∈ A, ℓ (φ a) = 0) (h1 : ∀ b ∈ B \ A, 0 < ℓ (φ b)) :
    coneOf φ A ⊓ coneOf φ B = coneOf φ (A ∩ B) := by
  have hz : ℓ 0 = 0 := by simpa using hsm 0 0 S.zero_mem
  have kA : ∀ x ∈ coneOf φ A, x ∈ S ∧ ℓ x = 0 := by
    intro x hx
    unfold coneOf at hx
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨a, ha, rfl⟩ := h; exact ⟨hS a, h0 a ha⟩
    | zero => exact ⟨S.zero_mem, hz⟩
    | add x y _ _ hx hy =>
      exact ⟨S.add_mem hx.1 hy.1, by rw [hadd _ hx.1 _ hy.1, hx.2, hy.2, add_zero]⟩
    | smul c x _ hx =>
      have := hsm c.1 x hx.1
      rw [hx.2, mul_zero] at this
      exact ⟨S.smul_mem c.1 hx.1, this⟩
  -- a nonnegative combination over `B` has nonnegative value, and value zero only over `A ∩ B`
  have kB : ∀ x ∈ coneOf φ B, x ∈ S ∧ 0 ≤ ℓ x ∧ (ℓ x = 0 → x ∈ coneOf φ (A ∩ B)) := by
    intro x hx
    unfold coneOf at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b, hb, rfl⟩ := h
      by_cases hbA : b ∈ A
      · exact ⟨hS b, (h0 b hbA).ge, fun _ => Submodule.subset_span ⟨b, ⟨hbA, hb⟩, rfl⟩⟩
      · have := h1 b ⟨hb, hbA⟩
        exact ⟨hS b, this.le, fun h => absurd h this.ne'⟩
    | zero => exact ⟨S.zero_mem, hz.ge, fun _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨S.add_mem hx.1 hy.1, ?_, fun h => ?_⟩
      · rw [hadd _ hx.1 _ hy.1]; exact add_nonneg hx.2.1 hy.2.1
      · rw [hadd _ hx.1 _ hy.1] at h
        have hx0 : ℓ x = 0 := by linarith [hx.2.1, hy.2.1]
        have hy0 : ℓ y = 0 := by linarith [hx.2.1, hy.2.1]
        exact Submodule.add_mem _ (hx.2.2 hx0) (hy.2.2 hy0)
    | smul c x _ hx =>
      have e : ℓ (c • x) = c.1 * ℓ x := hsm c.1 x hx.1
      refine ⟨S.smul_mem c.1 hx.1, by rw [e]; exact mul_nonneg c.2 hx.2.1, fun h => ?_⟩
      rw [e] at h
      rcases mul_eq_zero.1 h with hc | hx0
      · have : c = 0 := Subtype.ext hc
        rw [this, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ c (hx.2.2 hx0)
  apply le_antisymm
  · rintro x ⟨hA, hB⟩
    exact (kB x hB).2.2 (kA x hA).2
  · exact le_inf (coneOf_mono φ Set.inter_subset_left) (coneOf_mono φ Set.inter_subset_right)

theorem proof_9_3 : claim_9_3 := by
  intro X V W _ _ _ _ φ A B ℓ h0 h1
  refine ⟨exposing φ A B ℓ ⊤ (fun _ => trivial) (fun x _ y _ => map_add ℓ x y)
    (fun c x _ => by simp) h0 h1, fun T hT => ?_⟩
  -- the induced functional on the range of `T`
  classical
  let ℓ' : W → ℝ := fun y => if h : ∃ x, T x = y then ℓ h.choose else 0
  have hℓ : ∀ x, ℓ' (T x) = ℓ x := by
    intro x
    have h : ∃ x', T x' = T x := ⟨x, rfl⟩
    simp only [ℓ', dif_pos h]
    have h2 : h.choose - x ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, h.choose_spec, sub_self]
    have h3 := hT h2
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h3
  refine exposing (T ∘ φ) A B ℓ' (LinearMap.range T) (fun b => ⟨φ b, rfl⟩) ?_ ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_add, hℓ, hℓ, hℓ, map_add]
  · rintro c _ ⟨x, rfl⟩
    rw [← map_smul, hℓ, hℓ, map_smul, smul_eq_mul]
  · intro a ha
    exact (hℓ (φ a)).trans (h0 a ha)
  · intro b hb
    exact (h1 b hb).trans_eq (hℓ (φ b)).symm

end Nightfall.Realization
