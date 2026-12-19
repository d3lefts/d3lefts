import ArithmeticHeightBridge
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/- The finite binomial locus on a fixed support. This file proves its
   high-power capture using the actual pinned number-field theorem.
   It does not identify binomial components with connected split subtori. -/
open NumberField Module Real Finset
open scoped BigOperators
namespace Nightfall.Flagship

variable {K I J : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]

/-- Finite labels: a block representative for each term and a torsion
    phase for each term. No between-block exclusions enter the locus. -/
def retainedLabels (T : Finset K) (a : J → I → K) :
    Finset ((I → I) × (I → T)) :=
  Finset.univ.filter fun L =>
    ∀ j : J, ∀ k : I,
      (∑ i ∈ Finset.univ.filter (fun i => L.1 i = k), a j i * (L.2 i : K)) = 0

/-- The same finite list works for every input and exponent. -/
def binomialLocus (T : Finset K) (a : J → I → K) (v : I → K) : Prop :=
  ∃ L ∈ retainedLabels T a, ∀ i, v i = v (L.1 i) * (L.2 i : K)

/-- Every retained label implies the original equations, even if its
    blocks happen to merge at a point. -/
theorem binomialLocus_sound (T : Finset K) (a : J → I → K) (v : I → K)
    (h : binomialLocus T a v) : ∀ j, ∑ i : I, a j i * v i = 0 := by
  classical
  obtain ⟨L, hL, hv⟩ := h
  have hz := (Finset.mem_filter.mp hL).2
  intro j
  calc
    ∑ i : I, a j i * v i =
        ∑ i : I, a j i * (v (L.1 i) * (L.2 i : K)) ^ (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [pow_one, ← hv i]
    _ = ∑ k : I, Nightfall.FiniteClassification.grouped Finset.univ L.1
        (a j) (fun i => (L.2 i : K)) 1 k * (v k) ^ (1 : ℕ) :=
      Nightfall.FiniteClassification.grouping_identity _ _ _ _ _ _
    _ = 0 := by
      have hzero (k : I) : Nightfall.FiniteClassification.grouped
          Finset.univ L.1 (a j) (fun i => (L.2 i : K)) 1 k = 0 := by
        simpa [Nightfall.FiniteClassification.grouped] using hz j k
      simp [hzero]

/-- Construct the true torsion blocks directly from an arbitrary tuple
    of nonzero values. The same representative and phase functions work
    simultaneously for every equation and high exponent. -/
theorem uniform_grouping (a : J → I → K) (v : I → K) (hv : ∀ i, v i ≠ 0)
    (q : ℕ) (hq : 0 < q) (hroot : ∀ w : K, IsOfFinOrder w → w ^ q = 1)
    (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ k ≤ Fintype.card I, ∀ j : J,
        τ (t + 5) ^ k * (1 + (log (Fintype.card I) + absLogHeight (a j))) ≤ A) :
    ∃ r : I → I, ∃ η : I → K,
      (∀ i, η i ^ q = 1) ∧ (∀ i, v i = v (r i) * η i) ∧
      ∀ (n : ℕ), 2 ^ τ (t + 14) * A ≤ n → ∀ j : J,
        (∑ i : I, a j i * v i ^ n) = 0 ↔
          ∀ k : I, Nightfall.FiniteClassification.grouped
            Finset.univ r (a j) η n k = 0 := by
  classical
  let S : Finset K := Finset.univ.image (fun i : I => v i ^ q)
  let cls : I → S := fun i => ⟨v i ^ q, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hrep (b : S) : ∃ i : I, v i ^ q = (b : K) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.property
    exact ⟨i, hi⟩
  let rep : S → I := fun b => Classical.choose (hrep b)
  have hrep_eq (b : S) : v (rep b) ^ q = (b : K) := Classical.choose_spec (hrep b)
  have hcls (b : S) : cls (rep b) = b := Subtype.ext (hrep_eq b)
  have hsurj : Function.Surjective cls := fun b => ⟨rep b, hcls b⟩
  have hrepinj : Function.Injective rep := by
    intro b b' he
    calc
      b = cls (rep b) := (hcls b).symm
      _ = cls (rep b') := congrArg cls he
      _ = b' := hcls b'
  have hcard : Fintype.card S ≤ Fintype.card I := Fintype.card_le_of_surjective cls hsurj
  let β : S → K := fun b => v (rep b)
  let r : I → I := fun i => rep (cls i)
  let η : I → K := fun i => v i / β (cls i)
  have hb (b : S) : β b ≠ 0 := hv _
  have hβq (b : S) : β b ^ q = (b : K) := hrep_eq b
  have hη (i : I) : η i ^ q = 1 := by
    change (v i / β (cls i)) ^ q = 1
    rw [div_pow, hβq]
    change v i ^ q / v i ^ q = 1
    exact div_self (pow_ne_zero _ (hv i))
  have hfactor (i : I) : v i = β (cls i) * η i := by
    change v i = β (cls i) * (v i / β (cls i))
    field_simp [hb (cls i)] <;> ring
  have hnde (b b' : S) (h : IsOfFinOrder (β b / β b')) : b = b' := by
    have he := hroot _ h
    rw [div_pow, hβq, hβq] at he
    apply Subtype.ext
    have hne : (b' : K) ≠ 0 := by
      rw [← hβq b']
      exact pow_ne_zero _ (hb b')
    calc
      (b : K) = 1 * (b' : K) := (div_eq_iff hne).mp he
      _ = (b' : K) := one_mul _
  refine ⟨r, η, hη, hfactor, ?_⟩
  intro n hn j
  have hnc := Nightfall.Arithmetic.grouped_non_cancellation cls (a j) η β
    q n t τ A hq hη degree_le discr_le hn (hcard.trans card_le) hb hnde
    (height_le _ hcard j)
  have hsum : (∑ i : I, a j i * v i ^ n) =
      ∑ i : I, a j i * (β (cls i) * η i) ^ n := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hfactor i]
  rw [hsum, hnc]
  have heq (b : S) : Nightfall.FiniteClassification.grouped Finset.univ cls
      (a j) η n b = Nightfall.FiniteClassification.grouped Finset.univ r
      (a j) η n (rep b) := by
    unfold Nightfall.FiniteClassification.grouped
    have hf : Finset.univ.filter (fun i => cls i = b) =
        Finset.univ.filter (fun i => r i = rep b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun he => congrArg rep he, fun he => hrepinj he⟩
    rw [hf]
  constructor
  · intro h k
    by_cases hk : ∃ b : S, rep b = k
    · obtain ⟨b, rfl⟩ := hk
      rw [← heq b]
      exact h b
    · have hs : Finset.univ.filter (fun i => r i = k) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro he
        exact hk ⟨cls i, he⟩
      simp [Nightfall.FiniteClassification.grouped, hs]
  · intro h b
    rw [heq b]
    exact h (rep b)

/-- Direct composition with the pinned noncancellation theorem:
    a fixed finite family of binomial systems captures every high power
    of every nonzero tuple. The coefficient data and threshold bounds
    are fixed independently of the tuple. -/
theorem uniform_binomial_capture (T : Finset K) (a : J → I → K)
    (q : ℕ) (hq : 0 < q)
    (hT : ∀ w : K, w ∈ T ↔ w ^ q = 1)
    (hroot : ∀ w : K, IsOfFinOrder w → w ^ q = 1)
    (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ k ≤ Fintype.card I, ∀ j : J,
        τ (t + 5) ^ k * (1 + (log (Fintype.card I) + absLogHeight (a j))) ≤ A)
    (v : I → K) (hv : ∀ i, v i ≠ 0)
    (n : ℕ) (hn : 2 ^ τ (t + 14) * A ≤ n) :
    (∀ j, ∑ i : I, a j i * v i ^ n = 0) ↔
      binomialLocus T a (fun i => v i ^ n) := by
  classical
  constructor
  · intro h
    obtain ⟨r, η, hη, hfactor, hgroup⟩ :=
      uniform_grouping a v hv q hq hroot τ t A degree_le discr_le card_le height_le
    let phase : I → T := fun i => ⟨η i ^ n, (hT _).mpr (by
      rw [← pow_mul, Nat.mul_comm n q, pow_mul, hη i, one_pow])⟩
    refine ⟨(r, phase), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro j k
      change (∑ i ∈ Finset.univ.filter (fun i => r i = k), a j i * η i ^ n) = 0
      exact (hgroup n hn j).mp (h j) k
    · intro i
      change v i ^ n = v (r i) ^ n * η i ^ n
      rw [← mul_pow, ← hfactor i]
  · exact binomialLocus_sound T a _

/-- Eventual periodicity is a statement about the UNPOWERED tuple,
    not equality of the powered rational-point images. -/
theorem unpowered_equations_periodic (a : J → I → K)
    (q : ℕ) (hq : 0 < q) (hroot : ∀ w : K, IsOfFinOrder w → w ^ q = 1)
    (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ k ≤ Fintype.card I, ∀ j : J,
        τ (t + 5) ^ k * (1 + (log (Fintype.card I) + absLogHeight (a j))) ≤ A)
    (v : I → K) (hv : ∀ i, v i ≠ 0)
    (n m : ℕ) (hn : 2 ^ τ (t + 14) * A ≤ n)
    (hm : 2 ^ τ (t + 14) * A ≤ m) (hmod : n % q = m % q) :
    (∀ j, ∑ i : I, a j i * v i ^ n = 0) ↔
      (∀ j, ∑ i : I, a j i * v i ^ m = 0) := by
  classical
  obtain ⟨r, η, hη, _, hg⟩ :=
    uniform_grouping a v hv q hq hroot τ t A degree_le discr_le card_le height_le
  have hp (j : J) (k : I) := Nightfall.FiniteClassification.grouped_periodic
    Finset.univ r (a j) η q n m (fun i _ => hη i) hmod k
  constructor
  · intro h j
    apply (hg m hm j).mpr
    intro k
    rw [← hp j k]
    exact (hg n hn j).mp (h j) k
  · intro h j
    apply (hg n hn j).mpr
    intro k
    rw [hp j k]
    exact (hg m hm j).mp (h j) k

/-- Discharge the torsion-exponent premise using Mathlib's actual
    number-field torsion order, not an additional arithmetic axiom. -/
theorem numberField_torsion_power (w : K) (h : IsOfFinOrder w) :
    w ^ NumberField.Units.torsionOrder K = 1 := by
  have hp : 0 < orderOf w := orderOf_pos_iff.mpr h
  letI : NeZero (orderOf w) := ⟨hp.ne'⟩
  obtain ⟨d, hd⟩ := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
    (IsPrimitiveRoot.orderOf w)
  rw [hd, pow_mul, (IsPrimitiveRoot.orderOf w).pow_eq_one, one_pow]

section Polynomial

variable {D : Type} [Fintype D]

/-- An ordinary polynomial monomial on a fixed nonzero coordinate support. -/
def monomialValue (α : I → D → ℕ) (x : D → Kˣ) (i : I) : K :=
  ∏ d : D, (x d : K) ^ α i d

theorem monomialValue_ne_zero (α : I → D → ℕ) (x : D → Kˣ) (i : I) :
    monomialValue α x i ≠ 0 := by
  classical
  unfold monomialValue
  exact Finset.prod_ne_zero_iff.mpr (fun d _ => pow_ne_zero _ (Units.ne_zero (x d)))

theorem monomialValue_power (α : I → D → ℕ) (x : D → Kˣ) (n : ℕ) (i : I) :
    monomialValue α (fun d => x d ^ n) i = monomialValue α x i ^ n := by
  classical
  unfold monomialValue
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro d _
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, Nat.mul_comm n]

/-- Polynomial system on an arbitrary fixed support, with the actual
    number-field torsion order and a complete field root table supplied.
    There is no assumption of grouping or factorization of the inputs. -/
theorem uniform_polynomial_capture (T : Finset K) (a : J → I → K)
    (α : I → D → ℕ)
    (hT : ∀ w : K, w ∈ T ↔ w ^ NumberField.Units.torsionOrder K = 1)
    (τ : GrowthScale) (t : ℕ) (A : ℝ)
    (degree_le : finrank ℚ K ≤ τ t) (discr_le : log |(discr K : ℝ)| ≤ A)
    (card_le : Fintype.card I ≤ τ.dim t)
    (height_le : ∀ k ≤ Fintype.card I, ∀ j : J,
        τ (t + 5) ^ k * (1 + (log (Fintype.card I) + absLogHeight (a j))) ≤ A)
    (x : D → Kˣ) (n : ℕ) (hn : 2 ^ τ (t + 14) * A ≤ n) :
    (∀ j, ∑ i : I, a j i * monomialValue α (fun d => x d ^ n) i = 0) ↔
      binomialLocus T a (monomialValue α (fun d => x d ^ n)) := by
  have he : monomialValue α (fun d => x d ^ n) =
      (fun i => monomialValue α x i ^ n) := funext (monomialValue_power α x n)
  rw [he]
  exact uniform_binomial_capture T a _ (NumberField.Units.torsionOrder_pos K) hT
    numberField_torsion_power τ t A degree_le discr_le card_le height_le
    (monomialValue α x) (monomialValue_ne_zero α x) n hn

end Polynomial

#print axioms numberField_torsion_power
#print axioms monomialValue_power
#print axioms uniform_polynomial_capture
#print axioms binomialLocus_sound
#print axioms uniform_grouping
#print axioms uniform_binomial_capture
#print axioms unpowered_equations_periodic
end Nightfall.Flagship
