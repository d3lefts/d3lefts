import SymbolLog
import Mathlib.RingTheory.PowerSeries.Exp

namespace Nightfall.TensorCharacterV21
open Finset
open RealSeries
set_option maxHeartbeats 20000000

noncomputable def orderedPower {I : Type*} [DecidableEq I] (a : Finset I → ℝ) :
    ℕ → Finset I → ℝ
  | 0, S => if S = ∅ then 1 else 0
  | k+1, S => ∑ U ∈ S.powerset, a U * orderedPower a k (S \ U)

theorem orderedPower_congr {I : Type*} [DecidableEq I]
    (a b : Finset I → ℝ) (S : Finset I)
    (h : ∀ T ⊆ S, a T = b T) (k : ℕ) :
    orderedPower a k S = orderedPower b k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [orderedPower]
    apply Finset.sum_congr rfl
    intro U hU
    rw [h U (Finset.mem_powerset.mp hU),
      ih (S \ U) (fun T hT => h T (hT.trans Finset.sdiff_subset))]

theorem sq_one {I : Type*} [DecidableEq I] (S : Finset I) :
    squareCoeff (1 : PowerSeries (MvPolynomial I ℝ)) S =
      if S = ∅ then 1 else 0 := by
  classical
  by_cases h : S = ∅
  · subst S
    simp [squareCoeff,squareIndex,PowerSeries.coeff_one,MvPolynomial.coeff_one]
  · have hc : S.card ≠ 0 := fun hz => h (Finset.card_eq_zero.mp hz)
    simp [squareCoeff,PowerSeries.coeff_one,hc,h]

theorem homogeneous_one {I : Type*} [DecidableEq I] :
    SquareHomogeneous (1 : PowerSeries (MvPolynomial I ℝ)) := by
  classical
  intro n S hn
  by_cases hz : n = 0
  · subst n
    have hS : S ≠ ∅ := by intro h; subst S; exact hn rfl
    have hidx : 0 ≠ squareIndex S := by
      intro h
      apply hS
      apply squareIndex_injective
      simpa [squareIndex] using h.symm
    simp [PowerSeries.coeff_one,MvPolynomial.coeff_one,hidx]
  · simp [PowerSeries.coeff_one,hz]

theorem homogeneous_sub {I : Type*} [DecidableEq I]
    (F G : PowerSeries (MvPolynomial I ℝ))
    (hF : SquareHomogeneous F) (hG : SquareHomogeneous G) :
    SquareHomogeneous (F-G) := by
  intro n S h
  simp [map_sub,MvPolynomial.coeff_sub,hF n S h,hG n S h]

theorem homogeneous_pow {I : Type*} [DecidableEq I]
    (F : PowerSeries (MvPolynomial I ℝ)) (hF : SquareHomogeneous F) (k : ℕ) :
    SquareHomogeneous (F^k) := by
  induction k with
  | zero => simpa using (homogeneous_one (I := I))
  | succ k ih => rw [pow_succ']; exact squareHomogeneous_mul F _ hF ih

theorem squareCoeff_pow_ordered {I : Type*} [DecidableEq I]
    (F : PowerSeries (MvPolynomial I ℝ)) (hF : SquareHomogeneous F)
    (k : ℕ) (S : Finset I) :
    squareCoeff (F^k) S = orderedPower (squareCoeff F) k S := by
  induction k generalizing S with
  | zero => simpa [orderedPower] using sq_one S
  | succ k ih =>
    rw [pow_succ',graded_product_squareCoeff F _ hF (homogeneous_pow F hF k)]
    simp_rw [ih]
    rfl

theorem coeff_subst_range {I : Type*}
    (F A : PowerSeries (MvPolynomial I ℝ)) (hA : PowerSeries.constantCoeff A = 0)
    (n : ℕ) :
    PowerSeries.coeff n (F.subst A) =
      ∑ k ∈ range (n+1), PowerSeries.coeff k F * PowerSeries.coeff n (A^k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hn
  have hkn : n < k := by
    have h : ¬ k < n+1 := fun h => hn (Finset.mem_range.mpr h)
    omega
  have horder : (k : ℕ∞) ≤ (A^k).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hA
  have hz : PowerSeries.coeff n (A^k) = 0 :=
    PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hkn) horder)
  exact hk (by simp [hz])

theorem scalar_subst_homogeneous {I : Type*} [DecidableEq I]
    (F A : PowerSeries (MvPolynomial I ℝ)) (hA : PowerSeries.constantCoeff A = 0)
    (hHom : SquareHomogeneous A) (c : ℕ → ℝ)
    (hc : ∀ k, PowerSeries.coeff k F = MvPolynomial.C (c k)) :
    SquareHomogeneous (F.subst A) := by
  intro n S hn
  rw [coeff_subst_range F A hA]
  simp only [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [hc,MvPolynomial.coeff_C_mul,homogeneous_pow A hHom k n S hn,mul_zero]

theorem scalar_subst_square {I : Type*} [DecidableEq I]
    (F A : PowerSeries (MvPolynomial I ℝ)) (hA : PowerSeries.constantCoeff A = 0)
    (hHom : SquareHomogeneous A) (c : ℕ → ℝ)
    (hc : ∀ k, PowerSeries.coeff k F = MvPolynomial.C (c k))
    (S : Finset I) :
    squareCoeff (F.subst A) S =
      ∑ k ∈ range (S.card+1), c k * orderedPower (squareCoeff A) k S := by
  unfold squareCoeff at *
  rw [coeff_subst_range F A hA]
  simp only [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hc,MvPolynomial.coeff_C_mul]
  have h := squareCoeff_pow_ordered A hHom k S
  unfold squareCoeff at h
  rw [h]

noncomputable def logScalar (k : ℕ) : ℝ := if k=0 then 0 else (-1:ℝ)^(k+1)/(k:ℝ)
noncomputable def expScalar (k : ℕ) : ℝ := 1/(k.factorial:ℝ)

theorem log_coeff_scalar {I : Type*} (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.log (MvPolynomial I ℝ)) =
      MvPolynomial.C (logScalar k) := by
  rw [PowerSeries.coeff_log]
  by_cases h : k=0
  · simp [logScalar,h]
  · rw [if_neg h,IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial I ℝ)]
    simp [logScalar,h,MvPolynomial.algebraMap_eq]

theorem exp_coeff_scalar {I : Type*} (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.exp (MvPolynomial I ℝ)) =
      MvPolynomial.C (expScalar k) := by
  rw [PowerSeries.coeff_exp,IsScalarTower.algebraMap_apply ℚ ℝ (MvPolynomial I ℝ)]
  simp [expScalar,MvPolynomial.algebraMap_eq]

theorem log_homogeneous {I : Type*} [DecidableEq I]
    (F : PowerSeries (MvPolynomial I ℝ)) (h0 : PowerSeries.constantCoeff F = 1)
    (hF : SquareHomogeneous F) : SquareHomogeneous (PowerSeries.logOf F) := by
  unfold PowerSeries.logOf
  exact scalar_subst_homogeneous _ _ (by simp [h0])
    (homogeneous_sub F 1 hF homogeneous_one) logScalar log_coeff_scalar

theorem log_square_formula {I : Type*} [DecidableEq I]
    (F : PowerSeries (MvPolynomial I ℝ)) (h0 : PowerSeries.constantCoeff F = 1)
    (hF : SquareHomogeneous F) (S : Finset I) :
    squareCoeff (PowerSeries.logOf F) S =
      ∑ k ∈ range (S.card+1), logScalar k * orderedPower (squareCoeff (F-1)) k S := by
  unfold PowerSeries.logOf
  exact scalar_subst_square _ _ (by simp [h0])
    (homogeneous_sub F 1 hF homogeneous_one) logScalar log_coeff_scalar S

theorem log_restrict {I : Type*} [DecidableEq I] (w : Finset I → ℝ) (h0 : w ∅ = 1)
    (S U : Finset I) (hUS : U ⊆ S) :
    squareCoeff (PowerSeries.logOf (wSeries w S)) U =
      squareCoeff (PowerSeries.logOf (wSeries w U)) U := by
  rw [log_square_formula _ (RealLog.constant_wSeries w S h0) (wSeries_homogeneous w S),
    log_square_formula _ (RealLog.constant_wSeries w U h0) (wSeries_homogeneous w U)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply orderedPower_congr
  intro T hT
  unfold squareCoeff
  rw [map_sub,map_sub,MvPolynomial.coeff_sub,MvPolynomial.coeff_sub]
  change squareCoeff (wSeries w S) T - squareCoeff 1 T =
    squareCoeff (wSeries w U) T - squareCoeff 1 T
  rw [wSeries_squareCoeff w S T (hT.trans hUS),wSeries_squareCoeff w U T hT]

theorem exp_log_inverse {I : Type*}
    (F : PowerSeries (MvPolynomial I ℝ)) (h0 : PowerSeries.constantCoeff F = 1) :
    (PowerSeries.exp (MvPolynomial I ℝ)).subst (PowerSeries.logOf F) = F := by
  have hA : PowerSeries.HasSubst (F-1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [h0])
  unfold PowerSeries.logOf
  rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hA,
    PowerSeries.subst_exp_log,PowerSeries.subst_add hA,PowerSeries.subst_X hA]
  have hone : (1 : PowerSeries (MvPolynomial I ℝ)).subst (F-1) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hA, map_one]
  rw [hone]
  abel

-- Equation (6) in ordered-partition form: orderedPower enumerates disjoint
-- blocks by removing the first block and recursing on its complement.
-- Empty blocks contribute zero, and division by k! removes their ordering.
theorem symbol_log_partition {I G : Type*} [LinearOrder I] [AddCommGroup G]
    (p : I → G) (x : I → ℝ) (S : Finset I) :
    symbolMobius p x S =
      ∑ k ∈ range (S.card+1), expScalar k * orderedPower (symbolLog p x) k S := by
  let w := symbolMobius p x
  let F := wSeries w S
  have h0 := RealLog.constant_wSeries w S (symbol_mobius_empty p x)
  have hF := wSeries_homogeneous w S
  have h := scalar_subst_square (PowerSeries.exp (MvPolynomial I ℝ))
    (PowerSeries.logOf F) (PowerSeries.constantCoeff_logOf h0)
    (log_homogeneous F h0 hF) expScalar exp_coeff_scalar S
  rw [exp_log_inverse F h0] at h
  calc
    symbolMobius p x S = squareCoeff F S :=
      (wSeries_squareCoeff w S S (Finset.Subset.refl S)).symm
    _ = _ := by
      rw [h]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      apply orderedPower_congr
      intro T hT
      exact log_restrict w (symbol_mobius_empty p x) S T hT

theorem binary_small_primitive {I P : Type*} [LinearOrder I]
    (p : I → P → F2) (hn : ∀ i, p i ≠ 0) (hi : Function.Injective p)
    (S : Finset I) (hs : S.card ≤ 2) : Primitive p S := by
  intro C hC hne hz
  have hc := Finset.card_le_card hC
  have hp := Finset.card_pos.mpr hne
  by_cases h : C.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    apply hn a
    simpa [freq] using hz
  · have htwo : C.card = 2 := by omega
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp htwo
    have hsum : p a+p b = 0 := by simpa [freq,hab] using hz
    apply hab
    apply hi
    funext j
    have hj := congrFun hsum j
    change p a j + p b j = 0 at hj
    have hneg : -(p b j) = p b j := by
      generalize p b j = v
      fin_cases v <;> decide
    exact (eq_neg_of_add_eq_zero_left hj).trans hneg

theorem symbol_log_small_zero {I P : Type*} [LinearOrder I]
    (p : I → P → F2) (x : I → ℝ) (hn : ∀ i, p i ≠ 0)
    (hi : Function.Injective p) (S : Finset I) (hs : S.card ≤ 2) :
    symbolLog p x S = 0 :=
  primitive_symbol_log_zero p x S (binary_small_primitive p hn hi S hs)

end Nightfall.TensorCharacterV21
#print axioms Nightfall.TensorCharacterV21.symbol_log_partition
#print axioms Nightfall.TensorCharacterV21.symbol_log_small_zero
