import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic

open scoped BigOperators
namespace Nightfall.FiniteClassification

variable {K I B X : Type*} [CommSemiring K] [DecidableEq B] [Fintype B]

/-- A grouped row on the nonzero support. -/
def grouped (S : Finset I) (c : I → B) (a η : I → K) (n : ℕ) (j : B) : K :=
  ∑ i ∈ S.filter (fun i => c i = j), a i * η i ^ n

/-- Grouping is exact, without any independence assumption. -/
theorem grouping_identity (S : Finset I) (c : I → B) (a η : I → K) (β : B → K) (n : ℕ) :
    (∑ i ∈ S, a i * (β (c i) * η i) ^ n) =
      ∑ j : B, grouped S c a η n j * β j ^ n := by
  rw [← Finset.sum_fiberwise S c (fun i => a i * (β (c i) * η i) ^ n)]
  apply Finset.sum_congr rfl
  intro j hj
  unfold grouped
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hc := (Finset.mem_filter.mp hi).2
  rw [hc, mul_pow]
  ac_rfl

/-- The downstream exact zero-test equivalence, scoped to a supplied
noncancellation guarantee for the grouped row, not arbitrary linear independence. -/
theorem zero_iff_grouped_zero (S : Finset I) (c : I → B) (a η : I → K)
    (β : B → K) (n : ℕ)
    (hNoncancel : (∑ j : B, grouped S c a η n j * β j ^ n) = 0 →
      ∀ j, grouped S c a η n j = 0) :
    (∑ i ∈ S, a i * (β (c i) * η i) ^ n) = 0 ↔
      ∀ j, grouped S c a η n j = 0 := by
  rw [grouping_identity]
  constructor
  · exact hNoncancel
  · intro h
    simp [h]

/-- Torsion phases of order dividing q only use the exponent residue. -/
theorem grouped_periodic (S : Finset I) (c : I → B) (a η : I → K)
    (q n n' : ℕ) (hη : ∀ i ∈ S, η i ^ q = 1)
    (hmod : n % q = n' % q) (j : B) :
    grouped S c a η n j = grouped S c a η n' j := by
  unfold grouped
  apply Finset.sum_congr rfl
  intro i hi
  have hp := hη i (Finset.mem_filter.mp hi).1
  rw [pow_eq_pow_mod n hp, pow_eq_pow_mod n' hp, hmod]

/-- Consequently zero sets are identical for exponents in the same residue
class once the noncancellation guarantee applies to both grouped rows. -/
theorem zero_test_periodic (S : Finset I) (c : I → B) (a η : I → K)
    (β : B → K) (q n n' : ℕ) (hη : ∀ i ∈ S, η i ^ q = 1)
    (hmod : n % q = n' % q)
    (hN : (∑ j : B, grouped S c a η n j * β j ^ n) = 0 →
      ∀ j, grouped S c a η n j = 0)
    (hN' : (∑ j : B, grouped S c a η n' j * β j ^ n') = 0 →
      ∀ j, grouped S c a η n' j = 0) :
    (∑ i ∈ S, a i * (β (c i) * η i) ^ n) = 0 ↔
    (∑ i ∈ S, a i * (β (c i) * η i) ^ n') = 0 := by
  rw [zero_iff_grouped_zero S c a η β n hN,
    zero_iff_grouped_zero S c a η β n' hN']
  simp only [grouped_periodic S c a η q n n' hη hmod]

/-- Exact transfer from pointwise collision periodicity to injectivity. -/
theorem injective_iff_of_collision_equiv {Y : Type*} (F G : X → Y)
    (h : ∀ x y, F x = F y ↔ G x = G y) :
    Function.Injective F ↔ Function.Injective G := by
  constructor
  · intro hf x y hg
    exact hf ((h x y).mpr hg)
  · intro hg x y hf
    exact hg ((h x y).mp hf)

/-- Sufficient signatures with separating probes are precisely the
task-equivalence classes. The finite signature type may contain unrealized labels. -/
theorem signature_eq_iff_tasks {Sig T : Type*} (sig : X → Sig)
    (eval : T → Sig → Prop) (task : T → X → Prop)
    (hsound : ∀ t x, task t x ↔ eval t (sig x))
    (hsep : ∀ x y, (∀ t, eval t (sig x) ↔ eval t (sig y)) →
      sig x = sig y) (x y : X) :
    sig x = sig y ↔ ∀ t, task t x ↔ task t y := by
  constructor
  · intro h t
    rw [hsound, hsound, h]
  · intro h
    apply hsep
    intro t
    exact (hsound t x).symm.trans ((h t).trans (hsound t y))

/-- A complete list of realizable labels, with a witness for each, decides
every predicate that factors through the signature. -/
theorem exists_iff_finite_realized {Sig : Type*} [DecidableEq Sig]
    (sig : X → Sig) (realized : Finset Sig) (witness : Sig → X)
    (hcover : ∀ x, sig x ∈ realized)
    (hwitness : ∀ σ ∈ realized, sig (witness σ) = σ)
    (P : Sig → Prop) :
    (∃ x, P (sig x)) ↔ ∃ σ ∈ realized, P σ := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨sig x, hcover x, hx⟩
  · rintro ⟨σ, hσ, hp⟩
    exact ⟨witness σ, by simpa [hwitness σ hσ] using hp⟩

/-- A finite no-collision certificate gives injectivity, if the supplied
realized labels are complete and each collision/off-diagonal predicate
factors through its label. -/
theorem injective_iff_finite_no_collision {Y Sig : Type*} [DecidableEq Sig]
    (F : X → Y) (sig : X × X → Sig) (realized : Finset Sig)
    (witness : Sig → X × X)
    (hcover : ∀ xy, sig xy ∈ realized)
    (hwitness : ∀ σ ∈ realized, sig (witness σ) = σ)
    (bad : Sig → Prop)
    (hbad : ∀ xy, bad (sig xy) ↔ F xy.1 = F xy.2 ∧ xy.1 ≠ xy.2) :
    Function.Injective F ↔ ∀ σ ∈ realized, ¬bad σ := by
  constructor
  · intro hf σ hσ hb
    have h : bad (sig (witness σ)) := by rwa [hwitness σ hσ]
    have hc := (hbad (witness σ)).mp h
    exact hc.2 (hf hc.1)
  · intro h x y heq
    by_contra hne
    exact h (sig (x,y)) (hcover (x,y)) ((hbad (x,y)).mpr ⟨heq,hne⟩)

#print axioms grouping_identity
#print axioms zero_iff_grouped_zero
#print axioms grouped_periodic
#print axioms zero_test_periodic
#print axioms injective_iff_of_collision_equiv
#print axioms signature_eq_iff_tasks
#print axioms exists_iff_finite_realized
#print axioms injective_iff_finite_no_collision
end Nightfall.FiniteClassification
