import Nightfall.Neighborhood
import Nightfall.PhaseTable
import Nightfall.Transfer

namespace Nightfall.Recoverability

variable {Z : Type*}

/-- Exact scalar endpoint realization of any separated pair of scalar
    polynomial equations. This is not a quantum channel statement. -/
noncomputable def polynomialEndpoint {I : Type*} {m : ℕ}
    (F G : Fin m → MvPolynomial I ℝ)
    (hd : ∀ r z, ¬ (MvPolynomial.eval z (F r) = 0 ∧ MvPolynomial.eval z (G r) = 0)) :
    EndpointRealization (I → ℝ) m
      (fun r => {z | MvPolynomial.eval z (F r) = 0})
      (fun r => {z | MvPolynomial.eval z (G r) = 0}) := by
  let H := fun r z => MvPolynomial.eval z (F r)
  let J := fun r z => MvPolynomial.eval z (G r)
  have hp (r : Fin m) (z : I → ℝ) : 0 < (H r z)^2+(J r z)^2 := by
    have hn := hd r z
    by_contra h
    have hF : H r z = 0 := by nlinarith [sq_nonneg (J r z)]
    have hG : J r z = 0 := by nlinarith [sq_nonneg (H r z)]
    exact hn ⟨hF,hG⟩
  exact {
    visibility := fun r z => localNorm (H r z) (J r z)
    nonneg := fun r z => (localNorm_bounds (hp r z)).1
    le_one := fun r z => (localNorm_bounds (hp r z)).2
    zero_iff := fun r z => localNorm_zero (hp r z)
    one_iff := fun r z => localNorm_one (hp r z)
  }

/-- A fully instantiated scalar model for the simultaneous paired chains:
    all polynomial equations and all trace semantics are proved, and the
    scalar recovery function is built rather than postulated. -/
theorem scalar_two_chain_realization {K I : Type*} [Field K]
    [Fintype I] [DecidableEq I] {p m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (t : I → K) (e : K →+* ℝ) (ht : Function.Injective t)
    (hlen : Fintype.card I = p+m-1) (hm : 0 < m)
    (g : A → MvPolynomial (Fin p) K) (h : B → MvPolynomial (Fin p) K)
    (hab : Disjoint (zeroSet (fun i => MvPolynomial.map e (g i)))
      (zeroSet (fun i => MvPolynomial.map e (h i)))) :
    ∃ E : EndpointRealization (I → ℝ) m
        (fun r => cappedNeighborhood (e ∘ t)
          (zeroSet (fun i => MvPolynomial.map e (g i))) r.val)
        (fun r => cappedNeighborhood (e ∘ t)
          (zeroSet (fun i => MvPolynomial.map e (h i))) (m-1-r.val)),
      (∀ r (z : I → K), E.visibility r (e ∘ z) = 0 ↔
        z ∈ cappedNeighborhood t (zeroSet g) r.val) ∧
      (∀ r (z : I → K), E.visibility r (e ∘ z) = 1 ↔
        z ∈ cappedNeighborhood t (zeroSet h) (m-1-r.val)) := by
  classical
  choose F G hF hG hd htraceF htraceG using
    two_chain_geometry t e ht hlen hm g h hab
  let E := polynomialEndpoint F G hd
  let E' : EndpointRealization (I → ℝ) m
      (fun r => cappedNeighborhood (e ∘ t)
        (zeroSet (fun i => MvPolynomial.map e (g i))) r.val)
      (fun r => cappedNeighborhood (e ∘ t)
        (zeroSet (fun i => MvPolynomial.map e (h i))) (m-1-r.val)) :=
    { visibility := E.visibility
      nonneg := E.nonneg
      le_one := E.le_one
      zero_iff := fun r z => (E.zero_iff r z).trans (hF r z)
      one_iff := fun r z => (E.one_iff r z).trans (hG r z) }
  refine ⟨E',?_,?_⟩
  · intro r z
    exact (E.zero_iff r (e ∘ z)).trans (htraceF r z)
  · intro r z
    exact (E.one_iff r (e ∘ z)).trans (htraceG r z)

end Nightfall.Recoverability
