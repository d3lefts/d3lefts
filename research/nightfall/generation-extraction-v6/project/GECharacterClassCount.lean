import GEWeylRank

/-! §8.3: count actual code-dual characters rather than ambient
extensions. Restriction onto a subspace is surjective; its fibers are
translates of its kernel. Rank-nullity yields the exact multiplicity. -/
namespace Nightfall.GEv6.CharacterClassCount
open Finset Nightfall.GEv6.LocalMove Nightfall.GEv6.CharacterMarginals
open Nightfall.GEv6.WeylRank
open Classical

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

local instance dualFinite (U : Type*) [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] :
    Fintype (Module.Dual (ZMod 2) U) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : Module.Dual (ZMod 2) U => (f : U → ZMod 2))
    DFunLike.coe_injective)

def restrictDual (D : Submodule (ZMod 2) V) :
    Module.Dual (ZMod 2) V →ₗ[ZMod 2] Module.Dual (ZMod 2) D where
  toFun f := f.comp D.subtype
  map_add' f g := by ext x; rfl
  map_smul' a f := by ext x; rfl

theorem restrictDual_surjective (D : Submodule (ZMod 2) V) :
    Function.Surjective (restrictDual D) := by
  have hker : LinearMap.ker D.subtype = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  obtain ⟨rho,hrho⟩ := LinearMap.exists_leftInverse_of_injective D.subtype hker
  intro f
  refine ⟨f.comp rho,?_⟩
  apply LinearMap.ext
  intro x
  change f (rho (D.subtype x)) = f x
  have he := LinearMap.congr_fun hrho x
  change rho (D.subtype x) = x at he
  rw [he]

theorem dual_dimension (U : Type*) [AddCommGroup U] [Module (ZMod 2) U] [Fintype U] :
    Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U) = Module.finrank (ZMod 2) U := by
  first
  | exact Module.Dual.finrank_eq
  | exact Module.finrank_dual_eq
  | simp

theorem restrictDual_kernel_dimension (D : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (LinearMap.ker (restrictDual D)) =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D := by
  have h := LinearMap.finrank_range_add_finrank_ker (restrictDual D)
  rw [LinearMap.range_eq_top.mpr (restrictDual_surjective D)] at h
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Module.Dual (ZMod 2) D)) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) D) := by simp
  rw [htop, dual_dimension, dual_dimension] at h
  omega

def fiberEquiv (D : Submodule (ZMod 2) V) (l : Module.Dual (ZMod 2) V) :
    LinearMap.ker (restrictDual D) ≃
      {m : Module.Dual (ZMod 2) V // restrictDual D m = restrictDual D l} where
  toFun f := ⟨f.val + l, by rw [map_add, LinearMap.mem_ker.mp f.property, zero_add]⟩
  invFun m := ⟨m.val - l, by rw [LinearMap.mem_ker, map_sub, m.property, sub_self]⟩
  left_inv f := by apply Subtype.ext; simp
  right_inv m := by apply Subtype.ext; simp

theorem restriction_fiber_card (D : Submodule (ZMod 2) V) (l : Module.Dual (ZMod 2) V) :
    Nat.card {m : Module.Dual (ZMod 2) V // restrictDual D m = restrictDual D l} =
      2 ^ (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D) := by
  rw [← Nat.card_congr (fiberEquiv D l), Nat.card_eq_fintype_card]
  first
  | rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (restrictDual D)), ZMod.card]
  | rw [card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (restrictDual D)), ZMod.card]
  rw [restrictDual_kernel_dimension]

variable {n : ℕ} (C : Submodule (ZMod 2) (Word n))

def lowInCode (k : ℕ) : Submodule (ZMod 2) C := (lowSpan C k).comap C.subtype

def lowInCodeEquiv (k : ℕ) : lowSpan C k ≃ₗ[ZMod 2] lowInCode C k where
  toFun x := ⟨⟨x.val,lowSpan_le C k x.property⟩,x.property⟩
  invFun y := ⟨y.val.val,y.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; apply Subtype.ext; rfl

theorem lowInCode_dimension (k : ℕ) :
    Module.finrank (ZMod 2) (lowInCode C k) = Module.finrank (ZMod 2) (lowSpan C k) :=
  (lowInCodeEquiv C k).finrank_eq.symm

/-- Every character-class of the actual code dual has exactly
2^(r-a_k) elements, without counting duplicate ambient extensions. -/
theorem character_class_card (k : ℕ) (l : Module.Dual (ZMod 2) C) :
    Nat.card {m : Module.Dual (ZMod 2) C //
        restrictDual (lowInCode C k) m = restrictDual (lowInCode C k) l} =
      2 ^ (Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) (lowSpan C k)) := by
  rw [restriction_fiber_card,lowInCode_dimension]

theorem character_class_entropy_bits (k : ℕ) (l : Module.Dual (ZMod 2) C) :
    Real.log (Nat.card {m : Module.Dual (ZMod 2) C //
        restrictDual (lowInCode C k) m = restrictDual (lowInCode C k) l} : ℝ) / Real.log 2 =
      (Module.finrank (ZMod 2) C : ℝ) - Module.finrank (ZMod 2) (lowSpan C k) := by
  rw [character_class_card]
  push_cast
  rw [Real.log_pow, Nat.cast_sub (finrank_lowSpan_le C k)]
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-- The normalized character columns are mutually orthonormal. -/
theorem normalized_character_orthogonality (l m : Module.Dual (ZMod 2) C) :
    (∑ q : C, star (sgn (l q)) * sgn (m q)) / (Fintype.card C : ℂ) =
      if l = m then 1 else 0 := by
  simp_rw [star_sgn,sgn_mul,← LinearMap.sub_apply]
  rw [charSum C]
  have hcard : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : l = m <;> simp [h,sub_eq_zero,hcard]

end
end Nightfall.GEv6.CharacterClassCount
