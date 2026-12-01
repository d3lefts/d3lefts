import CausalObservationStage

/-! Deterministic guarded depth: physical prepasses followed by a fixed
number of information rounds. No expected-count-to-depth Markov loss.
Source candidates; exact-head kernel replay is required. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

theorem light_risk_entropy (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : LightState R A τ s) :
    risk P s ≤ (τ/2)*mass s + (A^2/2)*entropyCost P s := by
  have hi : 0 ≤ entropyCost P s :=
    info_nonneg P hP0 hP1 _ s.read s.weight rfl hs.1
  by_cases hr : risk P s ≤ (τ/2)*mass s
  · exact hr.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hi))
  · obtain ⟨hv,D,hD,hcap,hlight,hzero⟩ := hs
    obtain ⟨j,hj,hgain⟩ := light_posterior_max_gain P hP0 hP1
      s.weight hv s.target D hD A τ hA hτ hcap hlight _ hzero (lt_of_not_ge hr)
    have hc := info_chain_total P hP0 hP1 s.read j
      (Finset.mem_sdiff.mp hj).2 s.weight hv
    have hn : 0 ≤ ∑ b, Info P (insert j s.read) (upd P s.weight j b) :=
      Finset.sum_nonneg fun b _ => info_nonneg P hP0 hP1 _
        (insert j s.read) (upd P s.weight j b) rfl
        (fun θ => mul_nonneg (hv θ) (hP0 θ j b))
    have hle : informationGain P s.weight j ≤ entropyCost P s := by
      change informationGain P s.weight j ≤ Info P s.read s.weight
      linarith only [hc,hn]
    exact hgain.trans (add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _)

/-- Fixed-depth continuation including the zero-round branch. The
denominator max 1 b permits an aggregate zero-information argument
without requiring each prepass leaf to have the same residual budget. -/
theorem light_block_total (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : LightState R A τ s) (b : ℕ) :
    ∃ t : DTree ι α, legal P s t ∧ (∀ x, t.queries x ≤ b) ∧
      frontier P (risk P) s t ≤
        (τ/2)*mass s + ((A^2/2)/(max 1 b : ℕ))*entropyCost P s := by
  cases b with
  | zero =>
      refine ⟨.leaf (mmean P s.weight s.target) false,rfl,?_,?_⟩
      · intro x; simp [DTree.queries]
      · simpa [frontier] using light_risk_entropy P hP0 hP1 R A τ hA hτ s hs
  | succ b =>
      obtain ⟨t,ht,hq,hr⟩ := light_block P hP0 hP1 R A τ hA hτ s hs (b+1) (by omega)
      refine ⟨t,ht,hq,?_⟩
      have hm : max 1 (b+1) = b+1 := max_eq_right (by omega)
      rw [hm]
      convert hr using 1 <;> ring

/-- Heavy coordinates are removed by an actual tree before the fixed
information block. The integer depth bound is recovered at the prepass,
not by rounding an expected count. -/
theorem envelope_fixed_block (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : BoundedEnvelope R A s) (b : ℕ) :
    ∃ t : DTree ι α, legal P s t ∧
      (∀ x, t.queries x ≤ ⌊A^2/(2*τ)⌋₊ + b) ∧
      frontier P (risk P) s t ≤
        (τ/2)*mass s + ((A^2/2)/(max 1 b : ℕ))*entropyCost P s := by
  classical
  obtain ⟨hv,D,hD,hcap,hzero⟩ := hs
  obtain ⟨pre,hpre,hrel,hlight,hdepth,_⟩ :=
    heavy_prepass P hP0 hP1 R A τ hA hτ s hv D hD hcap hzero
  let C := LightState (Θ := Θ) (α := α) R A τ
  let Q (z : Posterior ι α Θ) (t : DTree ι α) : Prop :=
    legal P z t ∧ (∀ x, t.queries x ≤ b) ∧
      frontier P (risk P) z t ≤
        (τ/2)*mass z + ((A^2/2)/(max 1 b : ℕ))*entropyCost P z
  have hex (z : Posterior ι α Θ) (hz : C z) : ∃ t, Q z t :=
    light_block_total P hP0 hP1 R A τ hA hτ z hz b
  let next (z : Posterior ι α Θ) : DTree ι α :=
    if h : C z then (hex z h).choose else .leaf (mmean P z.weight z.target) false
  have hn (z : Posterior ι α Θ) (hz : C z) : Q z (next z) := by
    simpa [next,hz] using (hex z hz).choose_spec
  have graftLegal (z : Posterior ι α Θ) (u : DTree ι α)
      (hu : legal P z u) (hc : everyLeaf P C z u) : legal P z (graft P next z u) := by
    induction u generalizing z with
    | leaf c bad => exact (hn z hc).1
    | node j ts ih => exact ⟨hu.1,fun a => ih a _ (hu.2 a) (hc a)⟩
  have hlegal := graftLegal s pre hpre hlight
  refine ⟨graft P next s pre,hlegal,?_,?_⟩
  · intro x
    have hh := graft_depth P C next s pre hlight (fun z hz => (hn z hz).2.1) x
    have hp : pre.queries x ≤ ⌊A^2/(2*τ)⌋₊ := by
      exact Nat.le_floor (hdepth x)
    omega
  · rw [graft_frontier]
    have hh := frontier_leaf_le P C
      (fun z => frontier P (risk P) z (next z))
      (fun z => (τ/2)*mass z + ((A^2/2)/(max 1 b : ℕ))*entropyCost P z)
      s pre hlight (fun z hz => (hn z hz).2.2)
    rw [frontier_add,frontier_smul,frontier_smul,frontier_mass P hP1] at hh
    have hi := frontier_info_noninc P hP0 hP1 s pre hv hpre
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hi (by positivity)) _)

#print axioms Nightfall.CausalObservation.light_risk_entropy
#print axioms Nightfall.CausalObservation.light_block_total
#print axioms Nightfall.CausalObservation.envelope_fixed_block
end Nightfall.CausalObservation
