import ShufflePair

set_option autoImplicit false
namespace Nightfall.Shuffle

def BoundedShuffle {n : Nat} (k b : Nat) (x : Word n) : Prop :=
  ∃ t, 2 ≤ t ∧ t ≤ b ∧ ShuffleOfOrder k t x

def BoundedForces (k b n : Nat) : Prop :=
  ∀ x : Word n, InjectiveWord x → BoundedShuffle k b x

theorem bounded_clause_sound {n k b : Nat} {x : Word n}
    (hx : InjectiveWord x) (avoid : ¬ BoundedShuffle k b x) (c : Clause)
    (cert : RawCertificate) (hlo : 2 ≤ cert.order) (hhi : cert.order ≤ b)
    (h : rawCheck n k cert (clauseRel c) = true) :
    ClauseSat (wordVal x) c := by
  classical
  by_cases hs : ClauseSat (wordVal x) c
  · exact hs
  · exact False.elim (avoid ⟨cert.order,hlo,hhi,
      rawCheck_order_sound (clauseRel_sound hx (not_sat_allFalse hs)) h⟩)

theorem bounded_forces_unrestricted {k b n : Nat} (h : BoundedForces k b n) :
    Forces k n := by
  intro x hx
  obtain ⟨t,ht,_,hs⟩ := h x hx
  exact ⟨t,ht,hs⟩

/-- Main theorem with its actual order cap, not merely unrestricted forcing. -/
theorem bounded_exact_from_adjacent {k b n : Nat} (hn : 0<n)
    (upper : BoundedForces k b n) (lower : ¬ Forces k (n-1)) :
    ExactThreshold k n :=
  exact_from_adjacent hn (bounded_forces_unrestricted upper) lower

#print axioms bounded_clause_sound
#print axioms bounded_exact_from_adjacent
end Nightfall.Shuffle
