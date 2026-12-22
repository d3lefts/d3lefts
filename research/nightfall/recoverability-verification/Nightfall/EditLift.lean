import Mathlib.Data.Set.Basic

namespace Nightfall.Recoverability

variable {A Z I : Type*}

/-- Agreement outside a chosen edited set. -/
def AgreeOutside (S : Set I) (x y : I → Z) : Prop :=
  ∀ i, i ∉ S → x i = y i

def EditCylinder (φ : A → I → Z) (B : Set A) (S : Set I) : Set (I → Z) :=
  {z | ∃ a ∈ B, AgreeOutside S z (φ a)}

/-- A decoder of retained coordinates. It need only be correct on codewords
    and invariant under edits in S. -/
structure RetainedDecoder (φ : A → I → Z) (S : Set I) where
  decode : (I → Z) → A
  left_inv : ∀ a, decode (φ a) = a
  invariant : ∀ x y, AgreeOutside S x y → decode x = decode y

theorem cylinder_iff (φ : A → I → Z) (B : Set A) (S : Set I)
    (L : RetainedDecoder φ S) (z : I → Z) :
    z ∈ EditCylinder φ B S ↔
      L.decode z ∈ B ∧ AgreeOutside S z (φ (L.decode z)) := by
  constructor
  · rintro ⟨a, ha, h⟩
    have e : L.decode z = a := (L.invariant _ _ h).trans (L.left_inv a)
    rw [e]
    exact ⟨ha, h⟩
  · rintro ⟨h, e⟩
    exact ⟨L.decode z, h, e⟩

theorem codeword_cylinder_iff (φ : A → I → Z) (B : Set A) (S : Set I)
    (L : RetainedDecoder φ S) (a : A) :
    φ a ∈ EditCylinder φ B S ↔ a ∈ B := by
  rw [cylinder_iff φ B S L, L.left_inv]
  exact ⟨And.left, fun h => ⟨h, fun _ _ => rfl⟩⟩

def EditNeighborhood (φ : A → I → Z) (B : Set A) (F : Set (Set I)) : Set (I → Z) :=
  {z | ∃ S ∈ F, z ∈ EditCylinder φ B S}

theorem neighborhood_iff (φ : A → I → Z) (B : Set A) (F : Set (Set I))
    (L : ∀ S : Set I, S ∈ F → RetainedDecoder φ S) (z : I → Z) :
    z ∈ EditNeighborhood φ B F ↔ ∃ (S : Set I) (hS : S ∈ F),
      (L S hS).decode z ∈ B ∧ AgreeOutside S z (φ ((L S hS).decode z)) := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, (cylinder_iff φ B S (L S hS) z).mp h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, (cylinder_iff φ B S (L S hS) z).mpr h⟩

/-- Exact trace under a retained-coordinate decoder that preserves the subfield
    predicate. Abstract form of Theorem 4(2). -/
theorem cylinder_trace (φ : A → I → Z) (B rationalA : Set A)
    (rationalZ : Set (I → Z)) (S : Set I) (L : RetainedDecoder φ S)
    (preserves : ∀ z ∈ rationalZ, L.decode z ∈ rationalA)
    (z : I → Z) (hz : z ∈ rationalZ) :
    z ∈ EditCylinder φ B S ↔ z ∈ EditCylinder φ (B ∩ rationalA) S := by
  rw [cylinder_iff φ B S L, cylinder_iff φ (B ∩ rationalA) S L]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨⟨h, preserves z hz⟩, e⟩
  · rintro ⟨h, e⟩
    exact ⟨h.1, e⟩

end Nightfall.Recoverability
