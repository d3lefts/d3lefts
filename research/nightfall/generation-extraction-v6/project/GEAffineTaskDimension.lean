import GEAffineTaskCount

/-! Section 10.2: actual task restriction after a realized adaptive path.
Use the dual of W → V/U, whose kernel is W ∩ U. Thus the dimension of
the residual task image is dim W - dim(W ∩ U), not an assumed formula. -/
namespace Nightfall.PaperVIIAffinePosterior
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem spanDirections_eq_annihilator (U : Submodule K V) :
    spanDirections U = U.dualAnnihilator := by
  ext d
  change U ≤ d.ker ↔ d ∈ U.dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    exact LinearMap.mem_ker.mp (h hx)
  · intro h x hx
    exact LinearMap.mem_ker.mpr (h x hx)

theorem restriction_image_eq_dual_range (U W : Submodule K V) :
    (spanDirections U).map W.dualRestrict =
      (U.mkQ.comp W.subtype).dualMap.range := by
  rw [spanDirections_eq_annihilator, ← Submodule.range_dualMap_mkQ_eq]
  ext z
  constructor
  · rintro ⟨d, ⟨e, he⟩, hz⟩
    refine ⟨e, ?_⟩
    rw [← hz, ← he]
    rfl
  · rintro ⟨e, rfl⟩
    refine ⟨U.mkQ.dualMap e, ⟨e, rfl⟩, ?_⟩
    rfl

noncomputable def quotientRestrictionKernelEquiv (U W : Submodule K V) :
    (U.mkQ.comp W.subtype).ker ≃ₗ[K] (W ⊓ U : Submodule K V) := by
  let f := U.mkQ.comp W.subtype
  have hmem (x : f.ker) : (x.1 : V) ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    exact LinearMap.mem_ker.mp x.2
  have hback (x : ↥(W ⊓ U : Submodule K V)) : (⟨x.1,x.2.1⟩ : W) ∈ f.ker := by
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero U).mpr x.2.2
  refine
    { toFun := fun x => ⟨(x.1 : V),x.1.2,hmem x⟩
      invFun := fun x => ⟨⟨x.1,x.2.1⟩,hback x⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        rfl
      right_inv := by
        intro x
        apply Subtype.ext
        rfl
      map_add' := by
        intro x y
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        rfl }

theorem residual_restriction_dimension [FiniteDimensional K V]
    (U W : Submodule K V) :
    Module.finrank K ((spanDirections U).map W.dualRestrict) =
      Module.finrank K W - Module.finrank K (W ⊓ U : Submodule K V) := by
  rw [restriction_image_eq_dual_range,
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  have h := LinearMap.finrank_range_add_finrank_ker (U.mkQ.comp W.subtype)
  have he := (quotientRestrictionKernelEquiv U W).finrank_eq
  omega

theorem actual_task_residual_dimension [FiniteDimensional K V]
    (t : Tree K V) (s : Secret K V) (W : Submodule K V) :
    Module.finrank K (TaskImage t s W.dualRestrict) =
      Module.finrank K W - Module.finrank K (W ⊓ pathSpan t s : Submodule K V) :=
  residual_restriction_dimension (pathSpan t s) W

theorem finite_space_cardinality (F M : Type*) [Field F] [Fintype F]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] [Finite M] :
    Nat.card M = (Fintype.card F) ^ Module.finrank F M := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  let b := Module.finBasis F M
  exact (Fintype.card_congr b.equivFun.toEquiv).trans (by simp)

theorem binary_task_residual_cardinality {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (t : Tree (ZMod 2) V) (s : Secret (ZMod 2) V) (W : Submodule (ZMod 2) V)
    [Finite (Secret (ZMod 2) W)] :
    Nat.card (TaskImage t s W.dualRestrict) =
      2 ^ (Module.finrank (ZMod 2) W -
        Module.finrank (ZMod 2) (W ⊓ pathSpan t s : Submodule (ZMod 2) V)) := by
  rw [finite_space_cardinality (ZMod 2),actual_task_residual_dimension]
  simp

theorem binary_task_posterior_probability {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (t : Tree (ZMod 2) V) (s : Secret (ZMod 2) V) (W : Submodule (ZMod 2) V)
    [Finite (Secret (ZMod 2) V)] [Finite (Secret (ZMod 2) W)]
    (y : Secret (ZMod 2) W) (hy : y-W.dualRestrict s ∈ TaskImage t s W.dualRestrict) :
    (Nat.card (TaskFiber t s W.dualRestrict y) : ℝ) / Nat.card (TaskLeaf t s) =
      1 / (2 : ℝ) ^ (Module.finrank (ZMod 2) W -
        Module.finrank (ZMod 2) (W ⊓ pathSpan t s : Submodule (ZMod 2) V)) := by
  rw [uniform_task_probability t s W.dualRestrict y hy,
    binary_task_residual_cardinality t s W,Nat.cast_pow]
  norm_num

end Nightfall.PaperVIIAffinePosterior
