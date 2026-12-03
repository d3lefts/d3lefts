import GEQuotientPayment

/-! Lane A, §4.2: a positive harmonic-overlap direction is realizable by
at most two original labels, even after quotienting and merging masses.
This module is a source candidate pending focused Lean replay. -/
namespace Nightfall.GEv6
open Finset

section OriginalRows
variable {R G : Type*} [Fintype R] [Fintype G] [DecidableEq G]
  [AddCommGroup G]

/-- Positive mass in a pushed-forward branch distribution has a witness
among the original labels. Zero-mass labels never need to be chosen. -/
theorem positive_slice_original (c : R → G) (p : R → ℝ)
    (a : G) (ha : 0 < sliceMass c p a) :
    ∃ r : R, c r = a ∧ 0 < p r := by
  classical
  by_contra! hn
  have hsum : sliceMass c p a ≤ 0 := by
    unfold sliceMass
    apply Finset.sum_nonpos
    intro r _
    by_cases hr : c r = a
    · simpa [hr] using hn r hr
    · simp [hr]
  exact (not_lt_of_ge hsum) ha

/-- A positive harmonic overlap cannot arise from a direction absent
from the pairwise differences of surviving original rows. -/
theorem positive_overlap_original_pair (c : R → G) (p : R → ℝ)
    (hp : ∀ r, 0 ≤ p r) (d : G)
    (hd : 0 < overlap (sliceMass c p) translateEquiv d) :
    ∃ r s : R, 0 < p r ∧ 0 < p s ∧ c s = c r + d := by
  classical
  let q := sliceMass c p
  have hq : ∀ a, 0 ≤ q a := fun a => slice_nonneg c p hp a
  have hex : ∃ a : G, 0 < harmonic (q a) (q (a+d)) := by
    by_contra! hn
    have hle : overlap q translateEquiv d ≤ 0 := by
      unfold overlap
      apply Finset.sum_nonpos
      intro a _
      exact hn a
    exact (not_lt_of_ge hle) hd
  obtain ⟨a,ha⟩ := hex
  have hpa : 0 < q a := by
    by_contra! h
    have hz : q a = 0 := le_antisymm h (hq a)
    simp [harmonic,hz] at ha
  have hpb : 0 < q (a+d) := by
    by_contra! h
    have hz : q (a+d) = 0 := le_antisymm h (hq (a+d))
    simp [harmonic,hz] at ha
  obtain ⟨r,hr,hpr⟩ := positive_slice_original c p a hpa
  obtain ⟨s,hs,hps⟩ := positive_slice_original c p (a+d) hpb
  exact ⟨r,s,hpr,hps,by rw [hr,hs]⟩

end OriginalRows
end Nightfall.GEv6
