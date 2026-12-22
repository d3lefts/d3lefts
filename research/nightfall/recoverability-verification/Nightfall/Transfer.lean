import Nightfall.EditLift
import Nightfall.Core
import Mathlib.Basic.Real.Basic

namespace Nightfall.Recoverability

/-- A finite list of obstruction predicates with exact semantics. -/
structure Extraction (A : Type*) (bad : A → Prop) where
  count : ℕ
  template : Fin count → A → Prop
  exactness : ∀ a, bad a ↔ ∃ i, template i a

/-- Abstract endpoint semantics, NOT a construction of a quantum encoder. -/
structure EndpointRealization (Z : Type*) (m : ℕ)
    (failure perfect : Fin m → Set Z) where
  visibility : Fin m → Z → ℝ
  nonneg : ∀ r z, 0 ≤ visibility r z
  le_one : ∀ r z, visibility r z ≤ 1
  zero_iff : ∀ r z, visibility r z = 0 ↔ z ∈ failure r
  one_iff : ∀ r z, visibility r z = 1 ↔ z ∈ perfect r

theorem endpoint_separation {Z : Type*} {m : ℕ}
    {failure perfect : Fin m → Set Z}
    (E : EndpointRealization Z m failure perfect) (r : Fin m) (z : Z) :
    ¬ (z ∈ failure r ∧ z ∈ perfect r) := by
  rintro ⟨h, g⟩
  have h0 := (E.zero_iff r z).mpr h
  have h1 := (E.one_iff r z).mpr g
  exact zero_ne_one (h0.symm.trans h1)

/-- Conditional transport of exact arithmetic semantics through an edit lift
    and an endpoint realization. Neither EFSC nor physical realization is
    proved by this lemma: their semantic outputs are explicit inputs. -/
theorem transfer_zero_trace {A Z I : Type*} {m : ℕ}
    (bad : A → Prop) (C : Extraction A bad) (φ : A → I → Z)
    (F : Fin m → Set (Set I)) (rationalA : Set A)
    (rationalZ : Set (I → Z))
    (L : ∀ (r : Fin m) (S : Set I), S ∈ F r → RetainedDecoder φ S)
    (preserves : ∀ r S h z, z ∈ rationalZ → (L r S h).decode z ∈ rationalA)
    (U : Fin m → Set (I → Z))
    (E : EndpointRealization (I → Z) m
      (fun r => EditNeighborhood φ {a | ∃ i, C.template i a} (F r)) U)
    (r : Fin m) (z : I → Z) (hz : z ∈ rationalZ) :
    E.visibility r z = 0 ↔
      ∃ S ∈ F r, ∃ a ∈ rationalA, bad a ∧ AgreeOutside S z (φ a) := by
  rw [E.zero_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    have h' := (cylinder_trace φ {a | ∃ i, C.template i a} rationalA rationalZ S
      (L r S hS) (preserves r S hS) z hz).mp h
    rcases h' with ⟨a, ha, e⟩
    exact ⟨S, hS, a, ha.2, (C.exactness a).mpr ha.1, e⟩
  · rintro ⟨S, hS, a, ha, hb, e⟩
    exact ⟨S, hS, a, (C.exactness a).mp hb, e⟩

end Nightfall.Recoverability
