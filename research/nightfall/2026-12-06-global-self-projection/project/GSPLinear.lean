import GSPCore

namespace Nightfall.GSP

open scoped BigOperators

/-- Local dual functions constant on arbitrary encoder fibers. -/
def FiberConstant {K X Z : Type} [Field K] [AddCommGroup X] [Module K X]
    (e : X → Z) (l : X →ₗ[K] K) : Prop :=
  ∀ x y, e x = e y → l x = l y

def fiberDual {K X Z : Type} [Field K] [AddCommGroup X] [Module K X]
    (e : X → Z) : Submodule K (X →ₗ[K] K) where
  carrier := {l | FiberConstant e l}
  zero_mem' := by intro x y h; rfl
  add_mem' := by
    intro f g hf hg x y h
    change f x + g x = f y + g y
    rw [hf x y h, hg x y h]
  smul_mem' := by
    intro a f hf x y h
    change a * f x = a * f y
    rw [hf x y h]

/-- The manuscript uses these subspaces on a dependent product of local
vector spaces. This elementary edge lemma has arbitrary nonlinear encoders:
a same-label sender cannot affect a fiber-constant next-state observable. -/
theorem pullback_fiber {K X Y Z W : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (A : X →ₗ[K] Y) (e : X → Z) (f : Y → W) (offset : Y)
    (l : Y →ₗ[K] K) (hl : FiberConstant f l)
    (h : ∀ x y, e x = e y → f (A x + offset) = f (A y + offset)) :
    FiberConstant e (l.comp A) := by
  intro x y hxy
  have he := hl _ _ (h x y hxy)
  rw [map_add, map_add] at he
  change l (A x) = l (A y)
  exact add_right_cancel he

/-- A record row factors through the encoder if the full record does. -/
theorem record_row_fiber {K X Y Z : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (C : X →ₗ[K] Y) (e : X → Z) (dec : Z → Y)
    (h : ∀ x, dec (e x) = C x) (l : Y →ₗ[K] K) :
    FiberConstant e (l.comp C) := by
  intro x y hxy
  change l (C x) = l (C y)
  rw [← h x, ← h y, hxy]

/-- Any linear map constant on arbitrary encoder fibers induces a surjective
map from the encoder alphabet to its range, giving the precise cardinality
converse used in Theorem 3.1 and Corollary 3.2. -/
theorem range_card_le {K X Y Z : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (B : X →ₗ[K] Y) (e : X → Z) (he : Function.Surjective e)
    (h : ∀ x y, e x = e y → B x = B y)
    [Fintype Z] [Fintype (LinearMap.range B)] :
    Fintype.card (LinearMap.range B) ≤ Fintype.card Z := by
  classical
  let r : Z → X := fun z => Classical.choose (he z)
  have hr : ∀ z, e (r z) = z := fun z => Classical.choose_spec (he z)
  let b : Z → LinearMap.range B := fun z => ⟨B (r z), ⟨r z, rfl⟩⟩
  apply Fintype.card_le_of_surjective b
  intro y
  obtain ⟨x, hx⟩ := y.property
  refine ⟨e x, ?_⟩
  apply Subtype.ext
  change B (r (e x)) = y.val
  exact (h _ _ (hr _)).trans hx

/-- Factoring through a linear map via a right inverse, the actual
construction behind the weak and strong linear updates. -/
theorem factor_right_inverse {K X Y Z : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (B : X →ₗ[K] Y) (R : Y →ₗ[K] X) (F : X →ₗ[K] Z)
    (hr : ∀ y, B (R y) = y) (hk : ∀ x, B x = 0 → F x = 0) :
    ∀ x, F x = F (R (B x)) := by
  intro x
  have hz : B (x - R (B x)) = 0 := by
    rw [map_sub, hr, sub_self]
  have h := hk _ hz
  rw [map_sub] at h
  exact sub_eq_zero.mp h

end Nightfall.GSP
