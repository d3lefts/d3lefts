import Nightfall.AlgebraicLift
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace Nightfall.Recoverability

variable {K D I J A : Type*} [Field K] [DecidableEq K]
  [Fintype D] [Fintype I] [DecidableEq I] [Fintype J]

/-- The phase template type has finitely many values and is independent of
    all coefficients. No partition-normalization convention is necessary. -/
abbrev PhaseTemplate (I : Type*) (T : Finset K) [DecidableEq I] :=
  (S : Finset I) × ((S → S) × (S → T))

def survivingSlots (v : I → K) : Finset I :=
  Finset.univ.filter (fun i => v i ≠ 0)

def monomialRows (α : I → D ⊕ D → ℕ) (z : D ⊕ D → K) (i : I) : K :=
  ∏ d, z d ^ α i d

def labelAdmissible (α : I → D ⊕ D → ℕ) (T : Finset K)
    (L : PhaseTemplate I T) : Prop :=
  ∃ x y : D → K, x ≠ y ∧
    survivingSlots (monomialRows α (Sum.elim x y)) = L.1 ∧
    ∀ i : L.1, monomialRows α (Sum.elim x y) i =
      monomialRows α (Sum.elim x y) (L.2.1 i) * (L.2.2 i : K)

def labelZero (a : J → I → K) (T : Finset K) (L : PhaseTemplate I T) : Prop :=
  ∀ j : J, ∀ k : L.1,
    (∑ i ∈ Finset.univ.filter (fun i : L.1 => L.2.1 i = k),
      a j i * (L.2.2 i : K)) = 0

noncomputable def labelEquation (a : J → I → MvPolynomial A K)
    (T : Finset K) (L : PhaseTemplate I T) (j : J) (k : L.1) :
    MvPolynomial A K :=
  ∑ i ∈ Finset.univ.filter (fun i : L.1 => L.2.1 i = k),
    a j i * MvPolynomial.C (L.2.2 i : K)

theorem labelEquation_eval (a : J → I → MvPolynomial A K)
    (T : Finset K) (L : PhaseTemplate I T) (z : A → K) :
    (∀ j k, MvPolynomial.eval z (labelEquation a T L j k) = 0) ↔
      labelZero (fun j i => MvPolynomial.eval z (a j i)) T L := by
  classical
  simp [labelEquation,labelZero]

theorem label_phase_period (q M : ℕ) (r : K) (hr : r ^ q = 1) :
    r ^ (M*q+1) = r := by
  rw [pow_add, Nat.mul_comm M q, pow_mul, hr, one_pow, pow_one, one_mul]

theorem monomialRows_power (α : I → D ⊕ D → ℕ) (x y : D → K)
    (n : ℕ) (i : I) :
    monomialRows α (Sum.elim (fun d => x d^n) (fun d => y d^n)) i =
      (monomialRows α (Sum.elim x y) i)^n := by
  classical
  unfold monomialRows
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro d _
  cases d <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [← pow_mul, ← pow_mul, Nat.mul_comm n]

/-- Algebraic grouping has a direct exact proof. The converse of the
    grouping implication is the arithmetic height theorem, not this lemma. -/
theorem grouped_sum_zero {T : Finset K} {L : PhaseTemplate I T}
    (a : J → I → K) (v : I → K) (hn : ∀ i : I, i ∉ L.1 → v i = 0)
    (hv : ∀ i : L.1, v i = v (L.2.1 i) * (L.2.2 i : K))
    (hz : labelZero a T L) :
    ∀ j : J, ∑ i : I, a j i * v i = 0 := by
  classical
  intro j
  calc
    _ = ∑ i ∈ L.1, a j i * v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [hn i hi]
    _ = ∑ i : L.1, a j i * v i := (Finset.sum_coe_sort L.1 _).symm
    _ = ∑ i : L.1, a j i * (v (L.2.1 i) * (L.2.2 i : K)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hv i]
    _ = ∑ k : L.1,
      (∑ i ∈ Finset.univ.filter (fun i : L.1 => L.2.1 i = k),
        a j i * (L.2.2 i : K)) * v k := by
      rw [← Finset.sum_fiberwise Finset.univ L.2.1
        (fun i => a j i * (v (L.2.1 i) * (L.2.2 i : K)))]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      ac_rfl
    _ = 0 := by
      unfold labelZero at hz
      simp only [hz j, zero_mul, Finset.sum_const_zero]

/-- If the fixed template admits one non-diagonal point, every exponent
    1 mod q preserves all its grouped collisions. -/
theorem label_collision_at_progression (α : I → D ⊕ D → ℕ) (a : J → I → K)
    (T : Finset K) (L : PhaseTemplate I T) (q M : ℕ)
    (hroot : ∀ r ∈ T, r^q = 1)
    (hpow : Function.Injective (fun x : K => x^(M*q+1)))
    (hL : labelAdmissible α T L) (hz : labelZero a T L) :
    ∃ x y : D → K, x ≠ y ∧
      ∀ j : J, ∑ i : I, a j i *
        monomialRows α (Sum.elim (fun d => x d^(M*q+1)) (fun d => y d^(M*q+1))) i = 0 := by
  classical
  obtain ⟨x,y,hxy,hS,hv⟩ := hL
  refine ⟨x,y,hxy,?_⟩
  let v := monomialRows α (Sum.elim x y)
  let w := monomialRows α (Sum.elim (fun d => x d^(M*q+1)) (fun d => y d^(M*q+1)))
  have hw (i : I) : w i = v i^(M*q+1) := monomialRows_power α x y _ i
  apply grouped_sum_zero a w _ _ hz
  · intro i hi
    have e : v i = 0 := by
      by_contra he
      apply hi
      rw [← hS]
      simp [survivingSlots, v, he]
    rw [hw,e]
    simp
  · intro i
    have hv' : v i = v (L.2.1 i) * (L.2.2 i : K) := hv i
    rw [hw i, hw (L.2.1 i),hv',mul_pow,label_phase_period q M _ (hroot _ (L.2.2 i).property)]

/-- The parameter extraction deduction, separated from the two number-field
    inputs. Capture and eventual injectivity are supplied by EFSC, and every
    other part of the argument is a finite algebraic calculation here. -/
theorem finite_template_deduction (F : (D → K) → J → K)
    (α : I → D ⊕ D → ℕ) (a : J → I → K) (T : Finset K) (q : ℕ)
    (hrows : ∀ x y, F x = F y ↔ ∀ j, ∑ i, a j i * monomialRows α (Sum.elim x y) i = 0)
    (hroot : ∀ r ∈ T, r^q = 1)
    (hpow : ∀ M : ℕ, Function.Injective (fun x : K => x^(M*q+1)))
    (hcapture : ∃ M : ℕ, ∀ x y : D → K,
      F (fun d => x d^(M*q+1)) = F (fun d => y d^(M*q+1)) →
      ∃ L : PhaseTemplate I T,
        survivingSlots (monomialRows α
          (Sum.elim (fun d => x d^(M*q+1)) (fun d => y d^(M*q+1)))) = L.1 ∧
        (∀ i : L.1, monomialRows α
          (Sum.elim (fun d => x d^(M*q+1)) (fun d => y d^(M*q+1))) i =
          monomialRows α (Sum.elim (fun d => x d^(M*q+1)) (fun d => y d^(M*q+1)))
            (L.2.1 i) * (L.2.2 i : K)) ∧ labelZero a T L)
    (hgood : (∀ n : ℕ, 0 < n →
      ¬ Function.Injective (fun x : D → K => F (fun d => x d^n))) ∨
        ∃ M : ℕ, Function.Injective (fun x : D → K => F (fun d => x d^(M*q+1)))) :
    (∀ n : ℕ, 0 < n →
      ¬ Function.Injective (fun x : D → K => F (fun d => x d^n))) ↔
      ∃ L : PhaseTemplate I T, labelAdmissible α T L ∧ labelZero a T L := by
  classical
  constructor
  · intro hbad
    obtain ⟨M,hM⟩ := hcapture
    have hn := hbad (M*q+1) (by omega)
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨x,y,he,hne⟩ := hn
    obtain ⟨L,hS,hv,hz⟩ := hM x y he
    refine ⟨L,⟨(fun d => x d^(M*q+1)),(fun d => y d^(M*q+1)),?_,hS,hv⟩,hz⟩
    intro he
    apply hne
    funext d
    exact hpow M (congrFun he d)
  · rintro ⟨L,hL,hz⟩
    rcases hgood with hbad | ⟨M,hM⟩
    · exact hbad
    · exfalso
      obtain ⟨x,y,hne,he⟩ := label_collision_at_progression α a T L q M hroot
        (hpow M) hL hz
      exact hne (hM ((hrows _ _).mpr he))

end Nightfall.Recoverability
