import Nightfall.Evaluation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The exact linear Singleton lower bound: any injective retained-coordinate
    linear readout has at least as many coordinates as unknown coefficients. -/
theorem retained_dimension {p : ℕ} (J : Finset I)
    (f : (Fin p → K) →ₗ[K] (J → K)) (hf : Function.Injective f) :
    p ≤ J.card := by
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_pi] using h

theorem linear_singleton {p m : ℕ}
    (f : (Fin p → K) →ₗ[K] (I → K)) (hm : 0 < m)
    (hsize : m-1 ≤ Fintype.card I)
    (h : ∀ S : Finset I, S.card = m-1 →
      Function.Injective (fun a : Fin p → K => fun i : ↥(Finset.univ \ S) => f a i)) :
    p + m - 1 ≤ Fintype.card I := by
  classical
  obtain ⟨S,hsub,hS⟩ := Finset.exists_subset_card_eq
    (show m-1 ≤ (Finset.univ : Finset I).card by simpa using hsize)
  let F : (Fin p → K) →ₗ[K] (↥(Finset.univ \ S) → K) :=
    { toFun := fun a i => f a i
      map_add' := by intro a b; ext i; simp
      map_smul' := by intro c a; ext i; simp }
  have hi : Function.Injective F := h S hS
  have hc := retained_dimension (Finset.univ \ S) F hi
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hS] at hc
  omega

end Nightfall.Recoverability

namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Vacuity-free form of the Singleton bound. If at most m-1 coordinates
    can be deleted, injectivity itself forces a sufficient ambient length. -/
theorem linear_singleton_at_most {p m : ℕ}
    (f : (Fin p → K) →ₗ[K] (I → K)) (hp : 0 < p) (hm : 0 < m)
    (h : ∀ S : Finset I, S.card ≤ m-1 →
      Function.Injective (fun a : Fin p → K => fun i : ↥(Finset.univ \ S) => f a i)) :
    p+m-1 ≤ Fintype.card I := by
  classical
  by_cases hsize : m-1 ≤ Fintype.card I
  · exact linear_singleton f hm hsize (fun S hs => h S hs.le)
  · exfalso
    have hi := h Finset.univ (by rw [Finset.card_univ]; omega)
    have e : (fun i : ↥(Finset.univ \ (Finset.univ : Finset I)) => f (fun _ => 0) i) =
        fun i : ↥(Finset.univ \ (Finset.univ : Finset I)) => f (fun _ => 1) i := by
      funext i
      exact (by simpa using i.property : False).elim
    have he := congrFun (hi e) ⟨0,hp⟩
    exact zero_ne_one he

end Nightfall.Recoverability
