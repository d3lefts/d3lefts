import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace Nightfall.FiniteClassification

private theorem valRat_prod {I : Type*} (p : ℕ) [Fact p.Prime]
    (S : Finset I) (f : I → ℚ) (hf : ∀ j ∈ S, f j ≠ 0) :
    padicValRat p (∏ j ∈ S, f j) = ∑ j ∈ S, padicValRat p (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, padicValRat.mul, ih]
    · exact fun j hj => hf j (Finset.mem_insert_of_mem hj)
    · exact hf x (Finset.mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.mpr fun j hj => hf j (Finset.mem_insert_of_mem hj)

/-- Distinct rational primes detect every nonzero Laurent exponent vector.
This works with negative exponents and identifies each coordinate exactly. -/
theorem primeLaurent_valuation {I : Type*} [Fintype I] (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (e : I → ℤ) (i : I) :
    padicValRat (p i) (∏ j : I, (p j : ℚ) ^ (e j)) = e i := by
  classical
  letI : Fact (p i).Prime := ⟨hp i⟩
  rw [valRat_prod (p i) Finset.univ _ (fun j _ => zpow_ne_zero _ (by exact_mod_cast (hp j).ne_zero))]
  simp_rw [padicValRat.zpow]
  rw [Finset.sum_eq_single i]
  · rw [padicValRat.self (hp i).one_lt, mul_one]
  · intro j hj hji
    letI : Fact (p j).Prime := ⟨hp j⟩
    have hn : p i ≠ p j := fun h => hji (hi h).symm
    rw [padicValRat.of_nat, multiplicity_primes hn]
    simp
  · simp

/-- The same witness works inside every characteristic-zero field. In
particular, passing to a number field does not make a nontrivial rational
prime monomial torsion. -/
theorem not_torsion_primeLaurent {I K : Type*} [Fintype I] [Field K] [CharZero K]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (e : I → ℤ) (hne : ∃ i, e i ≠ 0) :
    ¬IsOfFinOrder (((∏ j : I, (p j : ℚ) ^ (e j)) : ℚ) : K) := by
  obtain ⟨i,hei⟩ := hne
  letI : Fact (p i).Prime := ⟨hp i⟩
  intro h
  obtain ⟨n,hn,hpow⟩ := h.exists_pow_eq_one
  let r : ℚ := ∏ j : I, (p j : ℚ) ^ (e j)
  have hQ : r ^ n = 1 := by
    apply (Rat.cast_injective (α := K))
    simpa only [Rat.cast_pow, Rat.cast_one, r] using hpow
  have hV := congrArg (padicValRat (p i)) hQ
  rw [padicValRat.pow, padicValRat.one] at hV
  change (n : ℤ) * padicValRat (p i) (∏ j : I, (p j : ℚ) ^ (e j)) = 0 at hV
  rw [primeLaurent_valuation p hp hi e i] at hV
  exact mul_ne_zero (by exact_mod_cast hn.ne') hei hV

#print axioms primeLaurent_valuation
#print axioms not_torsion_primeLaurent

/-- Once constrained torsion coordinates have been fixed, all exclusions
that have a nonzero free exponent vector are met by the same distinct-prime
assignment, irrespective of their torsion coefficients. -/
theorem exists_uniform_prime_witness (I K : Type*) [Fintype I] [Field K] [CharZero K] :
    ∃ p : I → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      ∀ (e : I → ℤ) (q : ℕ) (u ω : K),
        (∃ i, e i ≠ 0) → 0 < q → u^q = 1 → ω^q = 1 →
          u * (((∏ j : I, (p j : ℚ) ^ (e j)) : ℚ) : K) ≠ ω := by
  classical
  let toFin := Fintype.equivFin I
  let p : I → ℕ := fun i => Nat.nth Nat.Prime (toFin i).val
  have hp : ∀ i, (p i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hi : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp (Fin.val_injective.comp toFin.injective)
  refine ⟨p,hp,hi,?_⟩
  intro e q u ω he hq hu hw hEq
  apply not_torsion_primeLaurent (K := K) p hp hi e he
  refine (isOfFinOrder_iff_pow_eq_one).mpr ⟨q,hq,?_⟩
  have h := congrArg (fun z : K => z^q) hEq
  simpa only [mul_pow,hu,hw,one_mul] using h

#print axioms exists_uniform_prime_witness

/-- Exact feasibility for the free-exclusion problem left after diagonal
binomial constraints have been solved. A zero exponent row is the only
possible obstruction; all other rows share one prime assignment. -/
theorem free_torus_exclusions_iff {I J K : Type*} [Fintype I] [Field K] [CharZero K]
    (E : J → I → ℤ) (u ω : J → K) (q : ℕ) (hq : 0 < q)
    (hu : ∀ j, u j ^ q = 1) (hw : ∀ j, ω j ^ q = 1) :
    (∃ x : I → K, (∀ i, x i ≠ 0) ∧
      ∀ j, u j * (∏ i : I, x i ^ E j i) ≠ ω j) ↔
      ∀ j, (∀ i, E j i = 0) → u j ≠ ω j := by
  classical
  constructor
  · rintro ⟨x,_,hx⟩ j he
    simpa only [he, zpow_zero, Finset.prod_const_one, mul_one] using hx j
  · intro h
    obtain ⟨p,hp,_,hprime⟩ := exists_uniform_prime_witness I K
    refine ⟨fun i => (p i : K), fun i => Nat.cast_ne_zero.mpr (hp i).ne_zero, ?_⟩
    intro j
    by_cases he : ∀ i, E j i = 0
    · simpa only [he,zpow_zero,Finset.prod_const_one,mul_one] using h j he
    · have he' : ∃ i, E j i ≠ 0 := not_forall.mp he
      have h' := hprime (E j) q (u j) (ω j) he' hq (hu j) (hw j)
      simpa only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast] using h'

#print axioms free_torus_exclusions_iff
end Nightfall.FiniteClassification
