import RCThreshold
import Nightfall.RCPP.PositiveSeparation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Probability laws, positive cones and the distance bound -/

open scoped TensorProduct RealInnerProductSpace
open Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section General

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem tpow_smul (r : ℕ) (c : K) (x : V) : tpow K r (c • x) = c ^ r • tpow K r x := by
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin r => V))
    (fun _ => c) (fun _ => x)
  simpa [tpow] using h

theorem tpow_zero_vec {r : ℕ} (hr : 1 ≤ r) : tpow K r (0 : V) = 0 := by
  have h := tpow_smul r (0 : K) (0 : V)
  rwa [zero_smul, zero_pow (by omega), zero_smul] at h

/-- `P / J ≅ O` by the identity on representatives, for subspaces `J, P, O` of one space. -/
def QuotientIs (P J O : Submodule K V) : Prop :=
  ∃ e : (↥P ⧸ J.submoduleOf P) ≃ₗ[K] O, ∀ t : P, (e (Submodule.Quotient.mk t) : V) = t

theorem quotientIs_of_eq {P J O : Submodule K V} (hJ : J = ⊥) (hO : P = O) :
    QuotientIs P J O := by
  subst hO
  have h : J.submoduleOf P = ⊥ := by
    rw [hJ, Submodule.eq_bot_iff]
    intro x hx
    exact Subtype.ext hx
  exact ⟨Submodule.quotEquivOfEqBot _ h, fun t => rfl⟩

end General

section Obstruction

variable {K : Type} [Field K] [DecidableEq K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- Without a collision, `D` and `Z'_r` meet only at `0`. -/
theorem codeQuot_inter_localSet (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) {r : ℕ}
    (hr : 1 ≤ r) (hd : r ≤ dRel Φ W) :
    (codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet K (siteVec Φ W) r = {0} := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hx : x ∈ W := mem_of_mem_editSet hd ((mem_localSet_iff Φ W r (Φ x)).mp hy)
    show (wordSpace Φ W).mkQ (Φ x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, hx, rfl⟩
  · rintro rfl
    refine ⟨Submodule.zero_mem _, ?_⟩
    have h := (mem_localSet_iff Φ W r 0).mpr
      (mem_editSet.mpr ⟨∅, by rw [Finset.card_empty]; omega, Submodule.zero_mem _⟩)
    rwa [map_zero] at h

theorem moments_inter_eq_bot (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) {r : ℕ}
    (hr : 1 ≤ r) (hd : r ≤ dRel Φ W) :
    moments (K := K) r ((codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet K (siteVec Φ W) r) =
      ⊥ := by
  rw [codeQuot_inter_localSet Φ W hr hd, moments, Set.image_singleton, tpow_zero_vec hr,
    Submodule.span_zero_singleton]

/-- **Proposition 5.2, linear part.** Below the collision threshold the linear obstruction
`(L(D) ∩ L(Z'_r)) / L(D ∩ Z'_r)` is `O_r`. -/
theorem linear_obstruction [CharZero K] (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K))
    {r : ℕ} (hr : 1 ≤ r) (hd : r ≤ dRel Φ W) :
    @QuotientIs K _ (⨂[K] _ : Fin r, QuotSpace Φ W) _ _ (commonMoments Φ W r)
      (moments (K := K) r
        ((codeQuot Φ W : Set (QuotSpace Φ W)) ∩ localSet K (siteVec Φ W) r))
      (codeDefect Φ W r) := by
  have : Infinite K := CharZero.infinite K
  exact quotientIs_of_eq (moments_inter_eq_bot Φ W hr hd)
    (codeDefect_eq Φ W (Nat.cast_ne_zero.mpr r.factorial_ne_zero)).symm

end Obstruction

section Real

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- `K_φ(Y)`: nonnegative combinations of the powers `y^{⊗r}`, `y ∈ Y`. -/
def posMoments (r : ℕ) (Y : Set V) : Set (⨂[ℝ] _ : Fin r, V) :=
  {t | ∃ (κ : Type) (_ : Fintype κ) (b : κ → ℝ) (z : κ → V), (∀ l, 0 ≤ b l) ∧ (∀ l, z l ∈ Y) ∧
    t = ∑ l, b l • tpow ℝ r (z l)}

/-- `t` is the `r`-th moment of a finitely supported probability law on `Y`. -/
def IsLawMoment (r : ℕ) (Y : Set V) (t : ⨂[ℝ] _ : Fin r, V) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → ℝ) (y : κ → V), (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
    (∀ l, y l ∈ Y) ∧ t = ∑ l, p l • tpow ℝ r (y l)

theorem exists_odd_root {r : ℕ} (hr : Odd r) (a : ℝ) : ∃ c : ℝ, c ^ r = a := by
  have h0 : r ≠ 0 := by
    rintro rfl
    exact absurd hr (by decide)
  rcases le_total 0 a with h | h
  · exact ⟨a ^ ((r : ℝ)⁻¹), Real.rpow_inv_natCast_pow h h0⟩
  · refine ⟨-((-a) ^ ((r : ℝ)⁻¹)), ?_⟩
    rw [hr.neg_pow, Real.rpow_inv_natCast_pow (by linarith) h0, neg_neg]

/-- **Corollary 4.3(a), one side.** At odd order every signed moment on a set closed under
scaling is the moment of a probability law on that set. -/
theorem odd_isLawMoment {r : ℕ} (hr : Odd r) {Y : Set V} (h0 : (0 : V) ∈ Y)
    (hY : ∀ c : ℝ, ∀ y ∈ Y, c • y ∈ Y) {t : ⨂[ℝ] _ : Fin r, V} (ht : t ∈ moments r Y) :
    IsLawMoment r Y t := by
  obtain ⟨n, a, x, hx, rfl⟩ := (mem_moments_iff r Y t).mp ht
  have hr1 : 1 ≤ r := hr.pos
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  choose c hc using fun j => exists_odd_root hr (((n : ℝ) + 1) * a j)
  refine ⟨Option (Fin n), inferInstance, fun _ => ((n : ℝ) + 1)⁻¹,
    fun o => o.elim 0 fun j => c j • x j, fun _ => by positivity, ?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hn
  · intro o
    cases o with
    | none => exact h0
    | some j => exact hY _ _ (hx j)
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [tpow_zero_vec hr1, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tpow_smul, hc, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- **Proposition 5.2, odd order.** On a symmetric set the positive cone is the linear span. -/
theorem posMoments_odd {r : ℕ} (hr : Odd r) {Z : Set V} (hZ : ∀ z ∈ Z, -z ∈ Z) :
    posMoments r Z = (moments (K := ℝ) r Z : Set (⨂[ℝ] _ : Fin r, V)) := by
  ext t
  constructor
  · rintro ⟨κ, _, b, z, _, hz, rfl⟩
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨z l, hz l, rfl⟩)
  · intro ht
    obtain ⟨n, a, x, hx, rfl⟩ := (mem_moments_iff r Z t).mp ht
    have hneg : ∀ z : V, tpow ℝ r (-z) = -tpow ℝ r z := by
      intro z
      have h := tpow_smul r (-1 : ℝ) z
      rwa [hr.neg_one_pow, neg_one_smul, neg_one_smul] at h
    obtain ⟨w, b, hb, hw, hs⟩ := RCPP.odd_signed_eq_positive (tpow ℝ r) hneg Finset.univ x a
    refine ⟨Fin n, inferInstance, b, w, hb, fun l => ?_, hs⟩
    rcases hw l with h | h
    · rw [h]
      exact hx l
    · rw [h]
      exact hZ _ (hx l)

theorem posMoments_mono (r : ℕ) {Y Z : Set V} (h : Y ⊆ Z) : posMoments r Y ⊆ posMoments r Z := by
  rintro t ⟨κ, i, b, z, hb, hz, rfl⟩
  exact ⟨κ, i, b, z, hb, fun l => h (hz l), rfl⟩

theorem posMoments_subset (r : ℕ) (Y : Set V) :
    posMoments r Y ⊆ (moments (K := ℝ) r Y : Set (⨂[ℝ] _ : Fin r, V)) := by
  rintro t ⟨κ, _, b, z, _, hz, rfl⟩
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨z l, hz l, rfl⟩)

/-- **Proposition 5.2, even order** (Theorem 4.2 for tensors): signed moments on a subspace `D`
that are positive moments on `Z` are positive moments on `D ∩ Z`. -/
theorem moments_inter_posMoments {m : ℕ} (hm : 1 ≤ m) (D : Submodule ℝ V) (Z : Set V) :
    (moments (K := ℝ) (2 * m) (D : Set V) : Set (⨂[ℝ] _ : Fin (2 * m), V)) ∩ posMoments (2 * m) Z =
      posMoments (2 * m) ((D : Set V) ∩ Z) := by
  classical
  apply Set.Subset.antisymm
  · rintro t ⟨htD, κ, _, b, z, hb, hz, hbz⟩
    obtain ⟨n, a, x, hx, hax⟩ := (mem_moments_iff _ _ t).mp htD
    have hmom : ∀ ψ : Module.Dual ℝ V, ∑ j, a j * (ψ (x j)) ^ (2 * m) =
        ∑ l, b l * (ψ (z l)) ^ (2 * m) := by
      intro ψ
      have h := congrArg (prodFunctional (2 * m) fun _ => ψ) (hax.symm.trans hbz)
      simpa only [map_sum, map_smul, smul_eq_mul, prodFunctional_tpow] using h
    have hsupp := RCPP.even_moment_support Finset.univ Finset.univ x z a b (fun l _ => hb l) D
      (fun j _ => hx j) (by omega : 0 < m) hmom
    refine ⟨{l // 0 < b l}, inferInstance, fun l => b l.1, fun l => z l.1, fun l => l.2.le,
      fun l => ⟨hsupp l.1 (Finset.mem_univ _) l.2, hz l.1⟩, ?_⟩
    rw [hbz]
    have h1 : ∑ l, b l • tpow ℝ (2 * m) (z l) =
        ∑ l ∈ Finset.univ.filter (fun l => 0 < b l), b l • tpow ℝ (2 * m) (z l) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with h
      · rfl
      · rw [le_antisymm (not_lt.mp h) (hb l), zero_smul]
    rw [h1]
    exact Finset.sum_subtype _ (by simp) _
  · intro t ht
    exact ⟨posMoments_subset _ _ (posMoments_mono _ Set.inter_subset_left ht),
      posMoments_mono _ Set.inter_subset_right ht⟩

theorem posMoments_inter {m : ℕ} (hm : 1 ≤ m) (D : Submodule ℝ V) (Z : Set V) :
    posMoments (2 * m) (D : Set V) ∩ posMoments (2 * m) Z =
      posMoments (2 * m) ((D : Set V) ∩ Z) := by
  apply Set.Subset.antisymm
  · rintro t ⟨h1, h2⟩
    rw [← moments_inter_posMoments hm]
    exact ⟨posMoments_subset _ _ h1, h2⟩
  · intro t ht
    exact ⟨posMoments_mono _ Set.inter_subset_left ht,
      posMoments_mono _ Set.inter_subset_right ht⟩

end Real

section Laws

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem localSet_smul {K V : Type} [Field K] [AddCommGroup V] [Module K V] {ι : Type}
    (v : ι → V) (r : ℕ) (c : K) {y : V} (hy : y ∈ localSet K v r) : c • y ∈ localSet K v r := by
  unfold localSet at hy ⊢
  obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨S, Submodule.smul_mem _ c hS⟩

theorem zero_mem_localSet {K V : Type} [Field K] [AddCommGroup V] [Module K V] {ι : Type}
    (v : ι → V) {r : ℕ} (hr : 1 ≤ r) : (0 : V) ∈ localSet K v r :=
  Set.mem_iUnion.mpr ⟨⟨∅, by rw [Finset.card_empty]; omega⟩, Submodule.zero_mem _⟩

/-- **Corollary 4.3(a).** At odd order every element of `O_r` is the common `r`-th moment of a
probability law on `D` and one on `Z'_r`. -/
theorem odd_defect_realized (Φ : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : Submodule ℝ (σ → ℝ)) {r : ℕ}
    (hr : Odd r) {t : ⨂[ℝ] _ : Fin r, QuotSpace Φ W} (ht : t ∈ codeDefect Φ W r) :
    IsLawMoment r (codeQuot Φ W : Set (QuotSpace Φ W)) t ∧
      IsLawMoment r (localSet ℝ (siteVec Φ W) r) t := by
  classical
  have h := defect_eq_moments (siteVec Φ W) (codeQuot Φ W)
    (r := r) (Nat.cast_ne_zero.mpr r.factorial_ne_zero : (r.factorial : ℝ) ≠ 0)
  have ht' : t ∈ moments r (codeQuot Φ W : Set (QuotSpace Φ W)) ⊓
      moments r (localSet ℝ (siteVec Φ W) r) := by
    rw [← h]
    exact ht
  exact ⟨odd_isLawMoment hr (Submodule.zero_mem _) (fun c _ hy => Submodule.smul_mem _ c hy) ht'.1,
    odd_isLawMoment hr (zero_mem_localSet _ hr.pos) (fun c _ hy => localSet_smul _ r c hy) ht'.2⟩

end Laws

section Distance

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem pow_sum_le {κ : Type} [Fintype κ] (s : κ → ℝ) (hs : ∀ k, 0 ≤ s k) (n : ℕ) :
    (∑ k, s k) ^ (n + 1) ≤ (Fintype.card κ : ℝ) ^ n * ∑ k, s k ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
  · have := Fintype.card_eq_zero_iff.mp h
    simp
  · have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast h
    have h1 := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset κ)
      (fun _ => (Fintype.card κ : ℝ)⁻¹) s (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
      (fun k _ => hs k) (n + 1)
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hc.le (n + 1))
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul] at h2
    refine h2.trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp

/-- The distance to `D` in terms of an orthonormal basis of `D^⊥`. -/
theorem infDist_sq_le {κ : Type} [Fintype κ] (D : Submodule ℝ V) (ψ : OrthonormalBasis κ ℝ Dᗮ)
    (x : V) : Metric.infDist x (D : Set V) ^ 2 ≤ ∑ k, ⟪(ψ k : V), x⟫ ^ 2 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := D.exists_add_mem_mem_orthogonal x
  have h1 : Metric.infDist (y + z) (D : Set V) ≤ ‖z‖ := by
    refine (Metric.infDist_le_dist_of_mem hy).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left]
  have h2 : ∑ k, ⟪(ψ k : V), y + z⟫ ^ 2 = ‖z‖ ^ 2 := by
    have h3 := ψ.sum_sq_norm_inner_right ⟨z, hz⟩
    have h4 : ‖(⟨z, hz⟩ : Dᗮ)‖ = ‖z‖ := rfl
    rw [h4] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_add_right, real_inner_comm, (Submodule.mem_orthogonal D _).mp (ψ k).2 y hy,
      zero_add, Real.norm_eq_abs, sq_abs]
    rfl
  rw [h2]
  exact pow_le_pow_left₀ Metric.infDist_nonneg h1 2

/-- **Theorem 4.2, distance bound.** If a signed law on `D` and a positive law agree up to `ε`
in the `2m`-th moment along each vector of an orthonormal basis of `D^⊥`, the positive law has
`∑ b_l dist(z_l, D)^{2m} ≤ c^m ε`, `c = dim D^⊥`. -/
theorem distance_bound {κ α β : Type} [Fintype κ] [Fintype α] [Fintype β]
    (D : Submodule ℝ V) (ψ : OrthonormalBasis κ ℝ Dᗮ) {m : ℕ} (hm : 1 ≤ m)
    (a : α → ℝ) (x : α → V) (hx : ∀ j, x j ∈ D) (b : β → ℝ) (hb : ∀ l, 0 ≤ b l) (z : β → V)
    (ε : ℝ) (hε : ∀ k, |∑ l, b l * ⟪(ψ k : V), z l⟫ ^ (2 * m) -
      ∑ j, a j * ⟪(ψ k : V), x j⟫ ^ (2 * m)| ≤ ε) :
    ∑ l, b l * Metric.infDist (z l) (D : Set V) ^ (2 * m) ≤ (Fintype.card κ : ℝ) ^ m * ε := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hk : ∀ k, ∑ l, b l * ⟪(ψ k : V), z l⟫ ^ (2 * (n + 1)) ≤ ε := by
    intro k
    have h0 : ∑ j, a j * ⟪(ψ k : V), x j⟫ ^ (2 * (n + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [real_inner_comm, (Submodule.mem_orthogonal D _).mp (ψ k).2 _ (hx j),
        zero_pow (by omega), mul_zero]
    have h := hε k
    rw [h0, sub_zero] at h
    exact (le_abs_self _).trans h
  have hpt : ∀ l, Metric.infDist (z l) (D : Set V) ^ (2 * (n + 1)) ≤
      (Fintype.card κ : ℝ) ^ n * ∑ k, ⟪(ψ k : V), z l⟫ ^ (2 * (n + 1)) := by
    intro l
    calc Metric.infDist (z l) (D : Set V) ^ (2 * (n + 1))
        = (Metric.infDist (z l) (D : Set V) ^ 2) ^ (n + 1) := pow_mul _ _ _
      _ ≤ (∑ k, ⟪(ψ k : V), z l⟫ ^ 2) ^ (n + 1) :=
          pow_le_pow_left₀ (sq_nonneg _) (infDist_sq_le D ψ (z l)) _
      _ ≤ (Fintype.card κ : ℝ) ^ n * ∑ k, (⟪(ψ k : V), z l⟫ ^ 2) ^ (n + 1) :=
          pow_sum_le _ (fun _ => sq_nonneg _) n
      _ = _ := by simp only [pow_mul]
  calc ∑ l, b l * Metric.infDist (z l) (D : Set V) ^ (2 * (n + 1))
      ≤ ∑ l, b l * ((Fintype.card κ : ℝ) ^ n * ∑ k, ⟪(ψ k : V), z l⟫ ^ (2 * (n + 1))) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hpt l) (hb l)
    _ = (Fintype.card κ : ℝ) ^ n * ∑ k, ∑ l, b l * ⟪(ψ k : V), z l⟫ ^ (2 * (n + 1)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ (Fintype.card κ : ℝ) ^ n * ∑ _k : κ, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    _ = (Fintype.card κ : ℝ) ^ (n + 1) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Distance

end Nightfall.RealCond
