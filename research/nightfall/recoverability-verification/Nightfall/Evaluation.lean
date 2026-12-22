import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Nightfall.EditLift

open scoped BigOperators
open Polynomial
namespace Nightfall.Recoverability

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The exact polynomial-evaluation map in Theorem 4. -/
def evaluateCode {p : ℕ} (t : I → K) (a : Fin p → K) : I → K :=
  fun i => ∑ j, a j * t i ^ (j : ℕ)

/-- Explicit retained-coordinate interpolation in coefficient coordinates. -/
noncomputable def interpolateCoeffs (p : ℕ) (J : Finset I) (t z : I → K) :
    Fin p → K :=
  fun j => (Lagrange.interpolate J t z).coeff j.val

theorem interpolateCoeffs_left {p : ℕ} (J : Finset I)
    (t : I → K) (ht : Function.Injective t) (hJ : J.card = p) (a : Fin p → K) :
    interpolateCoeffs p J t (evaluateCode t a) = a := by
  classical
  let P := (Polynomial.degreeLTEquiv K p).symm a
  have hP : P.val.degree < (J.card : WithBot ℕ) := by
    rw [hJ]
    exact Polynomial.mem_degreeLT.mp P.property
  have hev (i : I) : P.val.eval (t i) = evaluateCode t a i := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv P.property]
    change (∑ j, (Polynomial.degreeLTEquiv K p) P j * t i ^ (j : ℕ)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hp : P.val = Lagrange.interpolate J t (evaluateCode t a) :=
    Lagrange.eq_interpolate_of_eval_eq _ ht.injOn hP (fun i _ => hev i)
  funext j
  change (Lagrange.interpolate J t (evaluateCode t a)).coeff j.val = a j
  rw [← hp]
  exact congrFun ((Polynomial.degreeLTEquiv K p).apply_symm_apply a) j

noncomputable def retainedInterpolation {p : ℕ} (t : I → K)
    (ht : Function.Injective t) (S : Set I) (J : Finset I)
    (hJ : J.card = p) (hret : ∀ i ∈ J, i ∉ S) :
    RetainedDecoder (evaluateCode (p := p) t) S where
  decode := interpolateCoeffs p J t
  left_inv := interpolateCoeffs_left J t ht hJ
  invariant := by
    intro x y h
    have e : Lagrange.interpolate J t x = Lagrange.interpolate J t y :=
      Lagrange.interpolate_eq_of_values_eq_on _ _ (fun i hi => h i (hret i hi))
    funext j
    exact congrArg (fun P : Polynomial K => P.coeff j.val) e

theorem retained_exists {p m : ℕ} (t : I → K) (ht : Function.Injective t)
    (hlen : Fintype.card I = p + m - 1) (hm : 0 < m)
    (S : Finset I) (hs : S.card < m) :
    Nonempty (RetainedDecoder (evaluateCode (p := p) t) (S : Set I)) := by
  classical
  have hcard : p ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hlen]
    omega
  obtain ⟨J, hsub, hJ⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨retainedInterpolation t ht S J hJ
    (fun i hi => (Finset.mem_sdiff.mp (hsub hi)).2)⟩

/-- Two distinct parameters cannot agree outside fewer than m edits. -/
theorem code_distance {p m : ℕ} (t : I → K) (ht : Function.Injective t)
    (hlen : Fintype.card I = p + m - 1) (hm : 0 < m)
    (S : Finset I) (hs : S.card < m) (a b : Fin p → K)
    (h : AgreeOutside (S : Set I) (evaluateCode t a) (evaluateCode t b)) : a = b := by
  obtain ⟨L⟩ := retained_exists t ht hlen hm S hs
  exact (L.left_inv a).symm.trans ((L.invariant _ _ h).trans (L.left_inv b))

/-- Separation of every pair of cylinders whose combined edit budget is less
than m. In particular this proves the paired failure/unit-chain disjointness. -/
theorem separated_cylinders {p m : ℕ} (t : I → K) (ht : Function.Injective t)
    (hlen : Fintype.card I = p + m - 1) (hm : 0 < m)
    (S T : Finset I) (hbudget : S.card + T.card < m)
    (A B : Set (Fin p → K)) (hab : Disjoint A B) :
    Disjoint (EditCylinder (evaluateCode t) A (S : Set I))
      (EditCylinder (evaluateCode t) B (T : Set I)) := by
  classical
  rw [Set.disjoint_left] at hab ⊢
  intro z hz hz'
  obtain ⟨a,ha,ea⟩ := hz
  obtain ⟨b,hb,eb⟩ := hz'
  have hst : (S ∪ T).card < m := lt_of_le_of_lt (Finset.card_union_le S T) hbudget
  have e : a = b := code_distance t ht hlen hm (S ∪ T) hst a b (by
    intro i hi
    have hn : i ∉ S ∧ i ∉ T := by simpa using hi
    exact (ea i hn.1).symm.trans (eb i hn.2))
  exact hab ha (e.symm ▸ hb)

theorem codeword_neighborhood_iff {p m : ℕ} (t : I → K)
    (ht : Function.Injective t) (hlen : Fintype.card I = p + m - 1)
    (hm : 0 < m) (s : ℕ) (hs : s < m) (A : Set (Fin p → K)) (a : Fin p → K) :
    (∃ S : Finset I, S.card ≤ s ∧ evaluateCode t a ∈ EditCylinder (evaluateCode t) A S) ↔ a ∈ A := by
  constructor
  · rintro ⟨S,hS,b,hb,h⟩
    have e := code_distance t ht hlen hm S (lt_of_le_of_lt hS hs) a b h
    simpa only [e] using hb
  · intro h
    exact ⟨∅, by simp, a, h, fun _ _ => rfl⟩

end Nightfall.Recoverability
