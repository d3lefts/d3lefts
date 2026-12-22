import Nightfall.AlgebraicLift
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Lattice

namespace Nightfall.Recoverability

variable {K B T : Type*} [Field K]

/-- Vanishing ideals via the kernels of all point evaluations. -/
noncomputable def vanishingIdeal (A : Set (B → K)) : Ideal (MvPolynomial B K) :=
  ⨅ a : A, RingHom.ker (MvPolynomial.eval a.val)

theorem mem_vanishingIdeal (A : Set (B → K)) (f : MvPolynomial B K) :
    f ∈ vanishingIdeal A ↔ ∀ a ∈ A, MvPolynomial.eval a f = 0 := by
  simp [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]

theorem vanishingIdeal_union (A : T → Set (B → K)) :
    vanishingIdeal (⋃ t, A t) = ⨅ t, vanishingIdeal (A t) := by
  ext f
  simp only [mem_vanishingIdeal, Ideal.mem_iInf, Set.mem_iUnion]
  constructor
  · intro h t a ha
    exact h a ⟨t,ha⟩
  · rintro h a ⟨t,ha⟩
    exact h t a ha

theorem vanishingIdeal_antitone {A C : Set (B → K)} (h : A ⊆ C) :
    vanishingIdeal C ≤ vanishingIdeal A := by
  intro f hf
  rw [mem_vanishingIdeal] at hf ⊢
  intro a ha
  exact hf a (h ha)

end Nightfall.Recoverability
