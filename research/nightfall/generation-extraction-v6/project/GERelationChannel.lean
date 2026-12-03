import GERelationAttainment

/-! The actual channel formulation of finite-relation generation.  Terms
with zero channel mass contribute zero; positivity of every output atom
ensures the marginal is positive wherever a channel row is positive. -/
namespace Nightfall.GEv6
open Finset Real
section
variable {X Z : Type*} [Fintype X] [Fintype Z]
variable (N : X → Z → Prop) [DecidableRel N]

def RelationChannel (r : X → Z → ℝ) : Prop :=
  (∀ x z, 0 ≤ r x z) ∧ (∀ x, ∑ z, r x z = 1) ∧
  (∀ x z, ¬ N x z → r x z = 0)

noncomputable def channelMarginal (p : X → ℝ) (r : X → Z → ℝ) (z : Z) : ℝ :=
  ∑ x, p x * r x z

noncomputable def rowKL (a b : Z → ℝ) : ℝ :=
  ∑ z, a z * (Real.log (a z) - Real.log (b z))

noncomputable def channelInformation (p : X → ℝ) (r : X → Z → ℝ) : ℝ :=
  ∑ x, p x * rowKL (r x) (channelMarginal p r)

theorem channel_marginal_law (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (r : X → Z → ℝ) (hr : RelationChannel N r) :
    CenterLaw (channelMarginal p r) := by
  classical
  refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (hr.1 x z), ?_⟩
  unfold channelMarginal
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hr.2.1, mul_one, hp1]

theorem channel_marginal_positive (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (r : X → Z → ℝ) (hr : RelationChannel N r)
    (x : X) (z : Z) (hz : 0 < r x z) :
    0 < channelMarginal p r z := by
  classical
  have h : p x*r x z ≤ channelMarginal p r z :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i).le (hr.1 i z)) (mem_univ x)
  exact (mul_pos (hp x) hz).trans_le h

theorem channel_neighborhood_positive (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (r : X → Z → ℝ) (hr : RelationChannel N r) (x : X) :
    0 < neighborhoodMass N (channelMarginal p r) x := by
  classical
  have hex : ∃ z, 0 < r x z := by
    by_contra! h
    have hs : (∑ z, r x z) ≤ 0 := Finset.sum_nonpos fun z _ => h z
    rw [hr.2.1 x] at hs
    norm_num at hs
  obtain ⟨z,hz⟩ := hex
  have hn : N x z := by
    by_contra h
    rw [hr.2.2 x z h] at hz
    exact (lt_irrefl 0) hz
  have hm := channel_marginal_positive N p hp r hr x z hz
  have hle : (if N x z then channelMarginal p r z else 0) ≤
      neighborhoodMass N (channelMarginal p r) x := by
    unfold neighborhoodMass
    have hnon (i : Z) : 0 ≤ (if N x i then channelMarginal p r i else 0) := by
      by_cases h : N x i
      · rw [if_pos h]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hp j).le (hr.1 j i)
      · simp [h]
    exact Finset.single_le_sum (fun i _ => hnon i) (mem_univ z)
  rw [if_pos hn] at hle
  exact hm.trans_le hle

/-- Gibbs inequality with the exact finite-support convention. -/
theorem rowKL_nonnegative (a b : Z → ℝ)
    (ha : CenterLaw a) (hb : CenterLaw b)
    (hs : ∀ z, 0 < a z → 0 < b z) :
    0 ≤ rowKL a b := by
  have h (z : Z) : a z - b z ≤ a z*(Real.log (a z)-Real.log (b z)) := by
    by_cases hz : a z = 0
    · simp [hz, hb.1 z]
    · have ha' : 0 < a z := lt_of_le_of_ne (ha.1 z) (Ne.symm hz)
      have hb' := hs z ha'
      have hl := Real.log_le_sub_one_of_pos (div_pos hb' ha')
      rw [Real.log_div hb'.ne' ha'.ne'] at hl
      have hm := mul_le_mul_of_nonneg_left hl ha'.le
      have he : a z*(b z/a z-1) = b z-a z := by field_simp [hz] <;> ring
      rw [he] at hm
      linarith
  have hh := Finset.sum_le_sum (fun z (_ : z ∈ (univ : Finset Z)) => h z)
  rw [Finset.sum_sub_distrib,ha.2,hb.2,sub_self] at hh
  exact hh

theorem reciprocal_is_channel (q : Z → ℝ) (hq : CenterLaw q)
    (ha : ∀ x, 0 < neighborhoodMass N q x) :
    RelationChannel N (reciprocalChannel N q) := by
  refine ⟨?_,reciprocal_channel_total N q ha,?_⟩
  · intro x z
    apply div_nonneg _ (ha x).le
    split <;> simp_all [hq.1 z]
  · intro x z hz
    simp [reciprocalChannel,hz]

theorem relation_row_kl_split (r : X → Z → ℝ) (hr : RelationChannel N r)
    (q : Z → ℝ) (ha : ∀ x, 0 < neighborhoodMass N q x)
    (hs : ∀ x z, 0 < r x z → 0 < q z) (x : X) :
    rowKL (r x) q = rowKL (r x) (reciprocalChannel N q x) +
      Real.log (1/neighborhoodMass N q x) := by
  classical
  have ht (z : Z) : r x z*(Real.log (r x z)-Real.log (q z)) =
      r x z*(Real.log (r x z)-Real.log (reciprocalChannel N q x z)) +
        r x z*Real.log (1/neighborhoodMass N q x) := by
    by_cases hz : r x z = 0
    · simp [hz]
    · have hpz : 0 < r x z := lt_of_le_of_ne (hr.1 x z) (Ne.symm hz)
      have hn : N x z := by
        by_contra h
        exact hz (hr.2.2 x z h)
      rw [reciprocalChannel,if_pos hn,Real.log_div (hs x z hpz).ne' (ha x).ne',
        one_div,Real.log_inv]
      ring
  unfold rowKL
  simp_rw [ht]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hr.2.1 x,one_mul]

theorem channel_information_lower (p : X → ℝ) (hp : ∀ x, 0 < p x)
    (r : X → Z → ℝ) (hr : RelationChannel N r) (hp1 : ∑ x, p x = 1) :
    centerObjective N p (channelMarginal p r) ≤ channelInformation p r := by
  have hq := channel_marginal_law N p (fun x => (hp x).le) hp1 r hr
  have ha := channel_neighborhood_positive N p hp r hr
  have hrec := reciprocal_is_channel N _ hq ha
  unfold centerObjective channelInformation
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hp x).le
  rw [relation_row_kl_split N r hr _ ha (channel_marginal_positive N p hp r hr) x]
  have h := rowKL_nonnegative (r x) (reciprocalChannel N (channelMarginal p r) x)
    ⟨hr.1 x,hr.2.1 x⟩ ⟨hrec.1 x,hrec.2.1 x⟩ (by
      intro z hz
      have hn : N x z := by
        by_contra hn
        rw [hr.2.2 x z hn] at hz
        exact (lt_irrefl 0) hz
      unfold reciprocalChannel
      rw [if_pos hn]
      exact div_pos (channel_marginal_positive N p hp r hr x z hz) (ha x))
  linarith

theorem reciprocal_information_exact (p : X → ℝ) (q : Z → ℝ)
    (hq : CenterLaw q) (ha : ∀ x, 0 < neighborhoodMass N q x)
    (hm : ∀ z, channelMarginal p (reciprocalChannel N q) z = q z) :
    channelInformation p (reciprocalChannel N q) = centerObjective N p q := by
  have he : channelMarginal p (reciprocalChannel N q) = q := funext hm
  unfold channelInformation centerObjective
  rw [he]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [relation_row_kl_split N _ (reciprocal_is_channel N q hq ha) q ha
    (by
      intro i z hz
      unfold reciprocalChannel at hz
      by_cases hn : N i z
      · rw [if_pos hn] at hz
        exact (div_pos_iff_of_pos_right (ha i)).mp hz
      · simp [hn] at hz) x]
  simp [rowKL]

/-- The primal over all feasible channels and the reciprocal dual attain
the same value, with no assumed minimizer or stationarity. -/
theorem finite_relation_channel_attainment [Nonempty Z] (p : X → ℝ)
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hN : ∀ x, ∃ z, N x z) :
    ∃ q : Z → ℝ, CenterLaw q ∧ (∀ x, 0 < neighborhoodMass N q x) ∧
      RelationChannel N (reciprocalChannel N q) ∧
      channelMarginal p (reciprocalChannel N q) = q ∧
      channelInformation p (reciprocalChannel N q) = centerObjective N p q ∧
      (∀ r : X → Z → ℝ, RelationChannel N r →
        channelInformation p (reciprocalChannel N q) ≤ channelInformation p r) ∧
      (∀ y : X → ℝ, (∀ x, 0 < y x) →
        (∀ z, (∑ x, if N x z then p x*y x else 0) ≤ 1) →
        (∑ x, p x*Real.log (y x)) ≤ channelInformation p (reciprocalChannel N q)) := by
  obtain ⟨q,hq,ha,hd,hm,hmin,hdual⟩ := finite_relation_attainment N p hp hp1 hN
  have hm' : ∀ z, channelMarginal p (reciprocalChannel N q) z = q z := hm
  have he := reciprocal_information_exact N p q hq ha hm'
  refine ⟨q,hq,ha,reciprocal_is_channel N q hq ha,funext hm',he,?_,?_⟩
  · intro r hr
    rw [he]
    exact (hmin _ (channel_marginal_law N p (fun x => (hp x).le) hp1 r hr)
      (channel_neighborhood_positive N p hp r hr)).trans
      (channel_information_lower N p hp r hr hp1)
  · intro y hy hyd
    rw [he]
    exact hdual y hy hyd
end
end Nightfall.GEv6
