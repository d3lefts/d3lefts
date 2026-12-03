import GEGeneration

/-! Theorem 12.2. Compact primal attainment using a continuous weighted
geometric product, so the singularity of the log at zero is not ignored.
Stationarity on the actual simplex yields a reciprocal dual witness.
The constructed conditional rows have the minimizing center law as marginal. -/
namespace Nightfall.GEv6
open Finset Real
section
variable {X Z : Type*} [Fintype X] [Fintype Z]

def CenterLaw (q : Z → ℝ) : Prop := (∀ z, 0 ≤ q z) ∧ ∑ z, q z = 1

theorem center_atom_le_one (q : Z → ℝ) (hq : CenterLaw q) (z : Z) : q z ≤ 1 := by
  classical
  have h := Finset.single_le_sum (fun i _ => hq.1 i) (mem_univ z)
  rwa [hq.2] at h

theorem center_simplex_compact : IsCompact {q : Z → ℝ | CenterLaw q} := by
  have he : {q : Z → ℝ | CenterLaw q} =
      Set.Icc (0 : Z → ℝ) 1 ∩ {q | (∑ z, q z) = 1} := by
    ext q
    constructor
    · intro h
      exact ⟨⟨h.1, center_atom_le_one q h⟩, h.2⟩
    · intro h
      exact ⟨h.1.1, h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun z _ => continuous_apply z) continuous_const)

variable (N : X → Z → Prop) [DecidableRel N]

theorem neighborhood_nonneg (q : Z → ℝ) (hq : CenterLaw q) (x : X) :
    0 ≤ neighborhoodMass N q x := by
  unfold neighborhoodMass
  exact Finset.sum_nonneg fun z _ => by by_cases h : N x z <;> simp [h, hq.1 z]

theorem neighborhood_le_one (q : Z → ℝ) (hq : CenterLaw q) (x : X) :
    neighborhoodMass N q x ≤ 1 := by
  unfold neighborhoodMass
  calc
    _ ≤ ∑ z, q z := Finset.sum_le_sum fun z _ => by
      by_cases h : N x z <;> simp [h, hq.1 z]
    _ = 1 := hq.2

theorem neighborhood_continuous (x : X) :
    Continuous (fun q : Z → ℝ => neighborhoodMass N q x) := by
  unfold neighborhoodMass
  apply continuous_finsetSum
  intro z _
  by_cases h : N x z
  · simpa only [h, if_true] using (continuous_apply z : Continuous (fun q : Z → ℝ => q z))
  · simpa only [h, if_false] using (continuous_const : Continuous (fun _ : Z → ℝ => (0 : ℝ)))

noncomputable def centerObjective (p : X → ℝ) (q : Z → ℝ) : ℝ :=
  ∑ x, p x * Real.log (1/neighborhoodMass N q x)

noncomputable def centerProduct (p : X → ℝ) (q : Z → ℝ) : ℝ :=
  ∏ x, neighborhoodMass N q x ^ p x

theorem centerProduct_continuous (p : X → ℝ) (hp : ∀ x, 0 < p x) :
    Continuous (centerProduct N p) := by
  unfold centerProduct
  apply continuous_finsetProd
  intro x _
  apply continuous_iff_continuousAt.mpr
  intro q
  have h : ContinuousAt (fun r : Z → ℝ => neighborhoodMass N r x) q :=
    (neighborhood_continuous N x).continuousAt
  exact (Real.continuousAt_rpow_const (neighborhoodMass N q x) (p x)
    (Or.inr (hp x).le)).comp (f := fun r : Z → ℝ => neighborhoodMass N r x) h

theorem centerProduct_pos (p : X → ℝ) (q : Z → ℝ)
    (ha : ∀ x, 0 < neighborhoodMass N q x) :
    0 < centerProduct N p q :=
  Finset.prod_pos fun x _ => Real.rpow_pos_of_pos (ha x) _

theorem centerObjective_eq_neg_log_product (p : X → ℝ) (q : Z → ℝ)
    (ha : ∀ x, 0 < neighborhoodMass N q x) :
    centerObjective N p q = -Real.log (centerProduct N p q) := by
  classical
  unfold centerObjective centerProduct
  rw [Real.log_prod (fun x _ => (Real.rpow_pos_of_pos (ha x) (p x)).ne'),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [one_div, Real.log_inv, Real.log_rpow (ha x), mul_neg]

/-- A positive feasible neighborhood law exists whenever all rows have
a permitted center and the center alphabet is nonempty. -/
theorem positive_center_exists [Nonempty Z] (hN : ∀ x, ∃ z, N x z) :
    ∃ q : Z → ℝ, CenterLaw q ∧ ∀ x, 0 < neighborhoodMass N q x := by
  classical
  let q : Z → ℝ := fun _ => 1/(Fintype.card Z : ℝ)
  have hn : (Fintype.card Z : ℝ) ≠ 0 := by positivity
  have hq : CenterLaw q := by
    refine ⟨fun _ => by dsimp [q]; positivity, ?_⟩
    simp [q, hn]
  refine ⟨q, hq, ?_⟩
  intro x
  obtain ⟨z, hz⟩ := hN x
  have hle : (if N x z then q z else 0) ≤ neighborhoodMass N q x := by
    unfold neighborhoodMass
    have hn (i : Z) : 0 ≤ (if N x i then q i else 0) := by
      by_cases h : N x i <;> simp [h, hq.1 i]
    exact Finset.single_le_sum (fun i _ => hn i) (mem_univ z)
  rw [if_pos hz] at hle
  exact (show 0 < q z by dsimp [q]; positivity).trans_le hle

theorem center_attainment (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (hfeas : ∃ q : Z → ℝ, CenterLaw q ∧ ∀ x, 0 < neighborhoodMass N q x) :
    ∃ q : Z → ℝ, CenterLaw q ∧ (∀ x, 0 < neighborhoodMass N q x) ∧
      ∀ r : Z → ℝ, CenterLaw r → (∀ x, 0 < neighborhoodMass N r x) →
        centerObjective N p q ≤ centerObjective N p r := by
  classical
  obtain ⟨q₀, hq₀, ha₀⟩ := hfeas
  obtain ⟨q, hq, hmax⟩ := (center_simplex_compact (Z := Z)).exists_isMaxOn
    ⟨q₀, hq₀⟩ (centerProduct_continuous N p hp).continuousOn
  have hpos : 0 < centerProduct N p q :=
    (centerProduct_pos N p q₀ ha₀).trans_le (hmax hq₀)
  have ha (x : X) : 0 < neighborhoodMass N q x := by
    by_contra! hn
    have hzero := le_antisymm hn (neighborhood_nonneg N q hq x)
    have hz : neighborhoodMass N q x ^ p x = 0 := by
      rw [hzero, Real.zero_rpow (hp x).ne']
    unfold centerProduct at hpos
    rw [Finset.prod_eq_zero (mem_univ x) hz] at hpos
    exact (lt_irrefl 0) hpos
  refine ⟨q, hq, ha, ?_⟩
  intro r hr har
  rw [centerObjective_eq_neg_log_product N p q ha,
    centerObjective_eq_neg_log_product N p r har]
  exact neg_le_neg (Real.log_le_log (centerProduct_pos N p r har) (hmax hr))

noncomputable def centerTilt (q : Z → ℝ) (z : Z) [DecidableEq Z] (t : ℝ) : Z → ℝ :=
  fun i => (1-t)*q i + t*(if i = z then 1 else 0)

theorem centerTilt_law [DecidableEq Z] (q : Z → ℝ) (hq : CenterLaw q) (z : Z)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    CenterLaw (centerTilt q z t) := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold centerTilt
    by_cases h : i = z
    · simp only [h, if_true, mul_one]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hq.1 z)) h0
    · simp only [h, if_false, mul_zero, add_zero]
      exact mul_nonneg (sub_nonneg.mpr h1) (hq.1 i)
  · unfold centerTilt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, mul_one,
      ← Finset.mul_sum]
    simp

theorem neighborhood_tilt [DecidableEq Z] (q : Z → ℝ) (z : Z) (t : ℝ) (x : X) :
    neighborhoodMass N (centerTilt q z t) x =
      neighborhoodMass N q x + t*((if N x z then 1 else 0)-neighborhoodMass N q x) := by
  classical
  unfold neighborhoodMass centerTilt
  have he : (∑ i, if N x i then (1-t)*q i+t*(if i = z then 1 else 0) else 0) =
      ∑ i, ((1-t)*(if N x i then q i else 0) +
        t*(if i = z then (if N x z then 1 else 0) else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = z
    · subst i; by_cases hn : N x z <;> simp [hn]
    · by_cases hn : N x i <;> simp [h, hn]
  rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases h : N x z <;> simp [h] <;> ring

/-- First-order condition along each simplex vertex. All neighborhoods
stay positive for t ≤ 1/2, so the derivative is of the actual objective. -/
theorem reciprocal_dual_feasible (p : X → ℝ) (hp1 : ∑ x, p x = 1)
    (q : Z → ℝ) (hq : CenterLaw q) (ha : ∀ x, 0 < neighborhoodMass N q x)
    (hmin : ∀ r : Z → ℝ, CenterLaw r → (∀ x, 0 < neighborhoodMass N r x) →
      centerObjective N p q ≤ centerObjective N p r) :
    ∀ z, (∑ x, if N x z then p x*(1/neighborhoodMass N q x) else 0) ≤ 1 := by
  classical
  intro z
  let a := neighborhoodMass N q
  let b : X → ℝ := fun x => if N x z then 1 else 0
  let f : ℝ → ℝ := fun t => ∑ x, -(p x * Real.log (a x+t*(b x-a x)))
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) (x : X) :
      0 < a x+t*(b x-a x) := by
    have hb : 0 ≤ b x := by dsimp [b]; split <;> norm_num
    have h := mul_pos (show 0 < 1-t by linarith [ht.2]) (ha x)
    have h' := mul_nonneg ht.1 hb
    change 0 < a x+t*(b x-a x)
    nlinarith
  have hobj (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
      f t = centerObjective N p (centerTilt q z t) := by
    unfold f centerObjective
    apply Finset.sum_congr rfl
    intro x _
    rw [neighborhood_tilt, one_div, Real.log_inv]
    change -(p x * Real.log (a x+t*(b x-a x))) =
      p x * -Real.log (a x+t*(b x-a x))
    ring
  have hminf : IsMinOn f (Set.Icc (0 : ℝ) (1/2)) 0 := by
    intro t ht
    have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1/2) := by constructor <;> norm_num
    change f 0 ≤ f t
    rw [hobj 0 hz, hobj t ht]
    have hzero : centerTilt q z 0 = q := by funext i; simp [centerTilt]
    rw [hzero]
    apply hmin _ (centerTilt_law q hq z t ht.1 (by linarith [ht.2]))
    intro x
    rw [neighborhood_tilt]
    exact hpos t ht x
  have hd (x : X) : HasDerivAt (fun t : ℝ => -(p x * Real.log (a x+t*(b x-a x))))
      (-(p x * ((b x-a x)/(a x)))) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => a x+t*(b x-a x)) (b x-a x) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (a x)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (b x-a x))
      convert h using 1 <;> simp [Pi.add_apply,id]
    have hne : a x+(0 : ℝ)*(b x-a x) ≠ 0 := by simpa using (ha x).ne'
    have hh := ((hlin.log hne).const_mul (p x)).neg
    convert hh using 1 <;> simp [Pi.neg_apply,div_eq_mul_inv,mul_comm]
  have hder : HasDerivAt f (∑ x, -(p x*((b x-a x)/a x))) 0 := by
    convert HasDerivAt.sum (s := (Finset.univ : Finset X)) (fun x _ => hd x) using 1
    funext t
    simp [f,Finset.sum_apply]
  have hseg : segment ℝ (0 : ℝ) (1/2) ⊆ Set.Icc (0 : ℝ) (1/2) := by
    rw [segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1/2)]
  have htang : (1/2 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) (1/2)) 0 := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnon := hminf.localize.hasFDerivWithinAt_nonneg
    hder.hasFDerivAt.hasFDerivWithinAt htang
  have hdernon : 0 ≤ ∑ x, -(p x*((b x-a x)/a x)) := by
    change 0 ≤ (1/2 : ℝ) * (∑ x, -(p x*((b x-a x)/a x))) at hnon
    linarith
  have hrewrite (x : X) : -(p x*((b x-a x)/a x)) =
      p x - (if N x z then p x*(1/neighborhoodMass N q x) else 0) := by
    by_cases h : N x z
    · simp [a, b, h]; field_simp [(ha x).ne']; ring
    · simp [a, b, h]; field_simp [(ha x).ne']
  rw [Finset.sum_congr rfl (fun x _ => hrewrite x), Finset.sum_sub_distrib, hp1] at hdernon
  linarith

noncomputable def reciprocalChannel (q : Z → ℝ) (x : X) (z : Z) : ℝ :=
  (if N x z then q z else 0) / neighborhoodMass N q x

theorem reciprocal_channel_total (q : Z → ℝ) (ha : ∀ x, 0 < neighborhoodMass N q x)
    (x : X) : ∑ z, reciprocalChannel N q x z = 1 := by
  unfold reciprocalChannel
  rw [← Finset.sum_div]
  exact div_self (ha x).ne'

/-- Complementary slackness: q has the same marginal after conditioning
on each permitted neighborhood with the reciprocal weights. -/
theorem reciprocal_channel_marginal (p : X → ℝ) (hp1 : ∑ x, p x = 1)
    (q : Z → ℝ) (hq : CenterLaw q) (ha : ∀ x, 0 < neighborhoodMass N q x)
    (hd : ∀ z, (∑ x, if N x z then p x*(1/neighborhoodMass N q x) else 0) ≤ 1) :
    ∀ z, ∑ x, p x * reciprocalChannel N q x z = q z := by
  classical
  let d : Z → ℝ := fun z => ∑ x, if N x z then p x*(1/neighborhoodMass N q x) else 0
  have hf (z : Z) : (∑ x, p x * reciprocalChannel N q x z) = q z * d z := by
    unfold d reciprocalChannel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : N x z <;> simp [h] <;> ring
  have htotal : (∑ z, q z * d z) = 1 := by
    simp_rw [← hf]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, reciprocal_channel_total N q ha, mul_one, hp1]
  have hzsum : (∑ z, q z * (1-d z)) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq.2, htotal, sub_self]
  have hzero (z : Z) : q z * (1-d z) = 0 := by
    have hn (i : Z) : 0 ≤ q i * (1-d i) :=
      mul_nonneg (hq.1 i) (sub_nonneg.mpr (hd i))
    have hl := Finset.single_le_sum (fun i _ => hn i) (mem_univ z)
    rw [hzsum] at hl
    exact le_antisymm hl (hn z)
  intro z
  rw [hf]
  have h := hzero z
  linarith [show q z*(1-d z) = q z-q z*d z by ring]

/-- Simultaneous primal and dual attainment and exact matching center
marginal, without assuming an optimizer or stationarity. -/
theorem finite_relation_attainment [Nonempty Z] (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (hN : ∀ x, ∃ z, N x z) :
    ∃ q : Z → ℝ, CenterLaw q ∧ (∀ x, 0 < neighborhoodMass N q x) ∧
      (∀ z, (∑ x, if N x z then p x*(1/neighborhoodMass N q x) else 0) ≤ 1) ∧
      (∀ z, ∑ x, p x * reciprocalChannel N q x z = q z) ∧
      (∀ r : Z → ℝ, CenterLaw r → (∀ x, 0 < neighborhoodMass N r x) →
        centerObjective N p q ≤ centerObjective N p r) ∧
      (∀ y : X → ℝ, (∀ x, 0 < y x) →
        (∀ z, (∑ x, if N x z then p x*y x else 0) ≤ 1) →
        (∑ x, p x * Real.log (y x)) ≤ centerObjective N p q) := by
  obtain ⟨q, hq, ha, hmin⟩ := center_attainment N p hp (positive_center_exists N hN)
  have hd := reciprocal_dual_feasible N p hp1 q hq ha hmin
  refine ⟨q, hq, ha, hd, reciprocal_channel_marginal N p hp1 q hq ha hd, hmin, ?_⟩
  intro y hy hydual
  exact relation_weak_duality N p y q (fun x => (hp x).le) hp1 hq.1 hq.2 ha hy hydual
end
end Nightfall.GEv6
