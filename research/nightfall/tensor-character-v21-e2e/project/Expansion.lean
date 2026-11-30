import SymbolPartition
import LogNorm
import Cluster
import Color

/-!
# The direct operator identity (manuscript v2.1, §5.3, Eq. (7))

For the canonical reduction `G x_S = x_{r(S)}` we prove, at every point of the
full independent sign cube,

  G P = ∑_k (1/k!) ∑_{(U_1,…,U_k) pairwise disjoint} ℓ(U_1)⋯ℓ(U_k) M_{U_1 ∪ ⋯ ∪ U_k} P,

where `ℓ(U)` is the coefficient of `z_U` in the squarefree logarithm of the
sign-function symbols (Eq. (5)–(6)).
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Selector (selector monomial monomial_abs)
open Nightfall.TensorCharacterV21 (reduce reduce_best symbol symbolMobius symbolLog
  canonicalCoeffs orderedPower expScalar tupleDisjoint colorOK
  symbol_mobius_reconstruct symbol_log_partition)
set_option maxHeartbeats 20000000
noncomputable section
attribute [local instance 10] Classical.propDecidable

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Real signs of a cube point. -/
def signs (x : I → Bool) : I → ℝ := fun i => sign (x i)

theorem signs_abs (x : I → Bool) (i : I) : |signs x i| = 1 := by
  unfold signs sign
  cases x i <;> simp

/-- The connected-logarithm coefficient `ℓ(U)` as a sign function. -/
def ellC {G : Type*} [AddCommGroup G] (p : I → G) (U : Finset I) (x : I → Bool) : ℝ :=
  symbolLog p (signs x) U

/-- The subset transform `H(U)` of the symbols, as a sign function. -/
def HC {G : Type*} [AddCommGroup G] (p : I → G) (U : Finset I) (x : I → Bool) : ℝ :=
  symbolMobius p (signs x) U

theorem symbolMobius_local {G : Type*} [AddCommGroup G] (p : I → G) (x y : I → ℝ)
    (U : Finset I) (h : ∀ i ∈ U, x i = y i) :
    symbolMobius p x U = symbolMobius p y U := by
  unfold symbolMobius Nightfall.TensorCharacterV12.Wave2.mobius
  apply Finset.sum_congr rfl
  intro T hT
  dsimp only
  rw [Nightfall.TensorCharacterV21.symbol_support p T x y
    (fun i hi => h i (Finset.mem_powerset.mp hT hi))]

theorem symbolLog_local {G : Type*} [AddCommGroup G] (p : I → G) (x y : I → ℝ)
    (U : Finset I) (h : ∀ i ∈ U, x i = y i) :
    symbolLog p x U = symbolLog p y U := by
  unfold symbolLog
  have hw : Nightfall.TensorCharacterV21.RealSeries.wSeries (symbolMobius p x) U =
      Nightfall.TensorCharacterV21.RealSeries.wSeries (symbolMobius p y) U := by
    unfold Nightfall.TensorCharacterV21.RealSeries.wSeries
    apply Finset.sum_congr rfl
    intro T hT
    rw [symbolMobius_local p x y T (fun i hi => h i (Finset.mem_powerset.mp hT hi))]
  rw [hw]

theorem ellC_local {G : Type*} [AddCommGroup G] (p : I → G) (U : Finset I) :
    Local (ellC p U) U := by
  intro x y hxy
  apply symbolLog_local
  intro i hi
  simp [signs, hxy i hi]

theorem ellC_bound {G : Type*} [AddCommGroup G] (p : I → G) (U : Finset I) (h : ℕ)
    (hU : U.card ≤ h) (x : I → Bool) :
    |ellC p U x| ≤ (2:ℝ)^h * (h:ℝ)^h :=
  Nightfall.TensorCharacterV21.symbol_log_norm_bound p (signs x) (signs_abs x) U h hU

theorem ellC_empty {G : Type*} [AddCommGroup G] (p : I → G) (x : I → Bool) :
    ellC p ∅ x = 0 := by
  have hp : Nightfall.TensorCharacterV21.Primitive p (∅ : Finset I) := by
    intro C hC hn
    exfalso
    exact hn.ne_empty (Finset.subset_empty.mp hC)
  exact Nightfall.TensorCharacterV21.primitive_symbol_log_zero p (signs x) ∅ hp

/-! ## Evaluation of the canonical reduction -/

theorem monomial_reduce {G : Type*} [AddCommGroup G] (p : I → G) (S : Finset I)
    (x : I → Bool) :
    monomial x (reduce p S) = monomial x S * symbol p S (signs x) := by
  have hsub : reduce p S ⊆ S := (reduce_best p S).1.1
  have hsplit : monomial x S = monomial x (S \ reduce p S) * monomial x (reduce p S) := by
    unfold monomial
    exact (Finset.prod_sdiff hsub).symm
  have hsym : symbol p S (signs x) = monomial x (S \ reduce p S) := rfl
  rw [hsplit, hsym]
  calc
    monomial x (reduce p S) =
        monomial x (reduce p S) *
          (monomial x (S \ reduce p S) * monomial x (S \ reduce p S)) := by
      rw [monomial_sq, mul_one]
    _ = _ := by ring

theorem ambientEval_def (x : I → Bool) (c : Coeff I) :
    ambientEval x c = ∑ S : Finset I, c S * monomial x S := rfl

theorem canonical_monomial {G : Type*} [AddCommGroup G] (p : I → G) (c : Coeff I)
    (x : I → Bool) :
    ambientEval x (canonicalCoeffs p c) = ∑ S : Finset I, c S * monomial x (reduce p S) := by
  rw [ambientEval_def]
  unfold canonicalCoeffs
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single (reduce p S)]
  · simp
  · intro T _ hT
    simp [Ne.symm hT]
  · simp

theorem sum_powerset_ite {M : Type*} [AddCommMonoid M] (S : Finset I) (F : Finset I → M) :
    ∑ U ∈ S.powerset, F U = ∑ U : Finset I, if U ⊆ S then F U else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext U
    simp
  · intro _ _
    rfl

theorem selector_eval_def (x : I → Bool) (U : Finset I) (c : Coeff I) :
    ambientEval x (selector U c) =
      ∑ S : Finset I, if U ⊆ S then c S * monomial x S else 0 := by
  rw [ambientEval_def]
  apply Finset.sum_congr rfl
  intro S _
  unfold selector
  split_ifs <;> simp

/-- `G = ∑_U H(U) M_U` (manuscript §5.3). -/
theorem canonical_eval {G : Type*} [AddCommGroup G] (p : I → G) (c : Coeff I)
    (x : I → Bool) :
    ambientEval x (canonicalCoeffs p c) =
      ∑ U : Finset I, HC p U x * ambientEval x (selector U c) := by
  rw [canonical_monomial]
  have h1 : ∀ S : Finset I, c S * monomial x (reduce p S) =
      ∑ U : Finset I, if U ⊆ S then c S * monomial x S * HC p U x else 0 := by
    intro S
    rw [monomial_reduce, ← symbol_mobius_reconstruct p (signs x) S, Finset.mul_sum,
      Finset.mul_sum, sum_powerset_ite]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs
    · unfold HC
      ring
    · rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  rw [selector_eval_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs
  · ring
  · simp

/-! ## Ordered partitions as disjoint tuples -/

theorem sum_tuple_succ {X M : Type*} [Fintype X] [AddCommMonoid M] (k : ℕ)
    (F : (Fin (k+1) → X) → M) :
    ∑ W, F W = ∑ V : X, ∑ W' : Fin k → X, F (Fin.cons V W') := by
  rw [← Fintype.sum_prod_type' (fun V (W' : Fin k → X) => F (Fin.cons V W'))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => X))
    (fun p => F (Fin.cons p.1 p.2)) F (fun _ => rfl)).symm

theorem biUnion_cons {k : ℕ} (V : Finset I) (W : Fin k → Finset I) :
    (univ : Finset (Fin (k+1))).biUnion (Fin.cons V W : Fin (k+1) → Finset I) =
      V ∪ (univ : Finset (Fin k)).biUnion W := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem prod_cons {k : ℕ} (f : Finset I → ℝ) (V : Finset I) (W : Fin k → Finset I) :
    (∏ i, f ((Fin.cons V W : Fin (k+1) → Finset I) i)) = f V * ∏ i, f (W i) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem tupleDisjoint_cons {k : ℕ} (V : Finset I) (W : Fin k → Finset I) :
    tupleDisjoint (Fin.cons V W : Fin (k+1) → Finset I) ↔
      tupleDisjoint W ∧ Disjoint V ((univ : Finset (Fin k)).biUnion W) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j l hjl
      have := h j.succ l.succ (fun e => hjl (Fin.succ_injective _ e))
      simpa only [Fin.cons_succ] using this
    · rw [Finset.disjoint_biUnion_right]
      intro j _
      have := h 0 j.succ (Fin.succ_ne_zero j).symm
      simpa only [Fin.cons_zero, Fin.cons_succ] using this
  · rintro ⟨h1, h2⟩ j l hjl
    rw [Finset.disjoint_biUnion_right] at h2
    cases j using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact False.elim (hjl rfl)
      | succ l =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact h2 l (Finset.mem_univ _)
    | succ j =>
      cases l using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (h2 j (Finset.mem_univ _)).symm
      | succ l =>
        simp only [Fin.cons_succ]
        exact h1 j l (fun e => hjl (congrArg Fin.succ e))

theorem shift_sum (V : Finset I) (F : Finset I → Finset I → ℝ) :
    (∑ U : Finset I, if V ⊆ U then F (U \ V) U else 0) =
      ∑ W : Finset I, if Disjoint V W then F W (V ∪ W) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun U => U \ V) (fun W => V ∪ W)
  · intro U _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.disjoint_sdiff
  · intro W _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_union_left
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact Finset.union_sdiff_of_subset hU
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    exact Finset.union_sdiff_cancel_left hW
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [Finset.union_sdiff_of_subset hU]

theorem orderedPower_tuple (a F : Finset I → ℝ) (k : ℕ) :
    ∑ U : Finset I, orderedPower a k U * F U =
      ∑ V : Fin k → Finset I,
        if tupleDisjoint V then (∏ i, a (V i)) * F ((univ : Finset (Fin k)).biUnion V)
        else 0 := by
  induction k generalizing F with
  | zero =>
    have hL : ∑ U : Finset I, orderedPower a 0 U * F U = F ∅ := by
      rw [Finset.sum_eq_single ∅]
      · simp [orderedPower]
      · intro U _ hU
        simp [orderedPower, hU]
      · simp
    have hR : ∀ V : Fin 0 → Finset I,
        (if tupleDisjoint V then (∏ i, a (V i)) * F ((univ : Finset (Fin 0)).biUnion V)
          else 0) = F ∅ := by
      intro V
      have hd : tupleDisjoint V := fun j => Fin.elim0 j
      rw [if_pos hd]
      simp
    rw [hL, Fintype.sum_unique, hR]
  | succ k ih =>
    let Gf : Finset I → Finset I → ℝ := fun V W => if Disjoint V W then F (V ∪ W) else 0
    have hA : ∑ U : Finset I, orderedPower a (k+1) U * F U =
        ∑ V : Finset I, a V * ∑ W : Finset I, orderedPower a k W * Gf V W := by
      have h1 : ∀ U : Finset I, orderedPower a (k+1) U * F U =
          ∑ V : Finset I, if V ⊆ U then a V * (orderedPower a k (U \ V) * F U) else 0 := by
        intro U
        simp only [orderedPower]
        rw [Finset.sum_mul, sum_powerset_ite]
        apply Finset.sum_congr rfl
        intro V _
        split_ifs
        · ring
        · simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro V _
      have h2 : (∑ U : Finset I, if V ⊆ U then a V * (orderedPower a k (U \ V) * F U) else 0) =
          a V * ∑ U : Finset I, if V ⊆ U then orderedPower a k (U \ V) * F U else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U _
        split_ifs <;> simp
      rw [h2, shift_sum V (fun W U => orderedPower a k W * F U)]
      congr 1
      apply Finset.sum_congr rfl
      intro W _
      simp only [Gf]
      split_ifs <;> simp
    rw [hA, sum_tuple_succ]
    apply Finset.sum_congr rfl
    intro V _
    rw [ih (Gf V), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    rw [tupleDisjoint_cons, prod_cons, biUnion_cons]
    simp only [Gf]
    by_cases hW : tupleDisjoint W <;>
      by_cases hV : Disjoint V ((univ : Finset (Fin k)).biUnion W) <;>
      simp [hW, hV] <;> ring

theorem orderedPower_eq_zero_of_lt (a : Finset I → ℝ) (ha : a ∅ = 0) :
    ∀ (k : ℕ) (U : Finset I), U.card < k → orderedPower a k U = 0
  | 0, U, h => absurd h (Nat.not_lt_zero _)
  | k+1, U, h => by
    simp only [orderedPower]
    apply Finset.sum_eq_zero
    intro V hV
    by_cases hv : V = ∅
    · rw [hv, ha, zero_mul]
    · have hVU := Finset.mem_powerset.mp hV
      have hpos : 0 < V.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv)
      have hle := Finset.card_le_card hVU
      have hlt : (U \ V).card < k := by
        rw [Finset.card_sdiff_of_subset hVU]
        omega
      rw [orderedPower_eq_zero_of_lt a ha k (U \ V) hlt, mul_zero]

/-- Expansion (7) evaluated at an arbitrary point of the full cube. -/
theorem canonical_expansion {G : Type*} [AddCommGroup G] (p : I → G) (c : Coeff I)
    (x : I → Bool) :
    ambientEval x (canonicalCoeffs p c) =
      ∑ k ∈ range (Fintype.card I + 1), expScalar k *
        ∑ V : Fin k → Finset I,
          if tupleDisjoint V then
            (∏ i, ellC p (V i) x) *
              sel ((univ : Finset (Fin k)).biUnion V) (fun y => ambientEval y c) x
          else 0 := by
  rw [canonical_eval]
  have hH : ∀ U : Finset I, HC p U x =
      ∑ k ∈ range (Fintype.card I + 1),
        expScalar k * orderedPower (fun V => ellC p V x) k U := by
    intro U
    unfold HC
    rw [symbol_log_partition p (signs x) U]
    apply Finset.sum_subset
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      have hU : U.card ≤ Fintype.card I := Finset.card_le_univ U
      exact Finset.mem_range.mpr (by omega)
    · intro k _ hk
      have hk' : U.card < k := by
        have := Finset.mem_range.not.mp hk
        omega
      have hz := orderedPower_eq_zero_of_lt (fun V => ellC p V x) (ellC_empty p x) k U hk'
      change expScalar k * orderedPower (fun V => ellC p V x) k U = 0
      rw [hz, mul_zero]
  simp_rw [hH, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have he := orderedPower_tuple (fun V => ellC p V x)
    (fun U => ambientEval x (selector U c)) k
  simp_rw [sel_eval]
  exact he

end
end Nightfall.TC21
