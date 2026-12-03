import GEInfoChain
import GERisk

/-! Section 7.2(a,b,e): actual adaptive read-tree information accounting.
Each read applies the arbitrary-latent observation chain, with the same
latent tracked through all descendants. No reoptimization of generators. -/
namespace Nightfall.GEv6
open Finset Real
section
variable {X T Y : Type*} [Fintype X] [Fintype T] [Fintype Y] [DecidableEq Y]

theorem generatorInfo_nonnegative (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hQ : ∀ t x, 0 ≤ Q t x) :
    0 ≤ generatorInfo w Q := by
  classical
  have hpoint (x : X) :
      (∑ t, w t * negMulLog (Q t x)) ≤ negMulLog (mixture w Q x) := by
    have h := Real.concaveOn_negMulLog.le_map_sum (t := univ)
      (w := w) (p := fun t => Q t x) (fun t _ => hw t) hw1 (fun t _ => hQ t x)
    simpa only [smul_eq_mul, mixture] using h
  have hsum : (∑ t, w t * entropy (Q t)) ≤ entropy (mixture w Q) := by
    unfold entropy
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => hpoint x
  exact sub_nonneg.mpr hsum

theorem child_weight_nonnegative (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t x, 0 ≤ Q t x) (y : Y) :
    ∀ t, 0 ≤ childWeight c w Q y t := by
  intro t
  unfold childWeight
  apply div_nonneg (mul_nonneg (hw t) (slice_nonneg c (Q t) (hQ t) y))
  exact slice_nonneg c (mixture w Q)
    (fun x => Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (hQ s x)) y

theorem child_row_nonnegative (c : X → Y) (Q : T → X → ℝ)
    (hQ : ∀ t x, 0 ≤ Q t x) (y : Y) :
    ∀ t x, 0 ≤ childRow c Q y t x := by
  intro t x
  unfold childRow conditionalMass
  apply div_nonneg _ (slice_nonneg c (Q t) (hQ t) y)
  split <;> simp_all

theorem child_common_support {K : Type*} (c : X → Y) (w : T → ℝ) (Q : T → X → ℝ)
    (cx : X → K) (ct : T → K)
    (hs : ∀ t x, w t * Q t x ≠ 0 → cx x = ct t) (y : Y) :
    ∀ t x, childWeight c w Q y t * childRow c Q y t x ≠ 0 → cx x = ct t := by
  intro t x h
  apply hs
  intro hzero
  rcases mul_eq_zero.mp hzero with hw | hq
  · simp [childWeight, hw] at h
  · simp [childRow, conditionalMass, hq] at h

end

section Tree
variable {X T : Type*} {I A : Type} [Fintype X] [Fintype T] [Fintype A] [DecidableEq A]

noncomputable def extractedInfo (obs : I → X → A) (w : T → ℝ) (Q : T → X → ℝ) :
    ReadTree I A → ℝ
  | .stop _ => 0
  | .read i next =>
      generatorInfo w (observationRows (obs i) Q) +
        ∑ a, sliceMass (obs i) (mixture w Q) a *
          extractedInfo obs (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)

noncomputable def residualInfo (obs : I → X → A) (w : T → ℝ) (Q : T → X → ℝ) :
    ReadTree I A → ℝ
  | .stop _ => generatorInfo w Q
  | .read i next =>
      ∑ a, sliceMass (obs i) (mixture w Q) a *
        residualInfo obs (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)

/-- Initial latent information is exactly the extracted and residual
information of every adaptive tree. Each recursion uses its own posterior
weights and conditional rows, but retains the latent's identity. -/
theorem adaptive_information_ledger (obs : I → X → A) :
    ∀ (n : ℕ) (w : T → ℝ) (Q : T → X → ℝ) (t : ReadTree I A),
      (∀ s, 0 ≤ w s) → (∀ s x, 0 ≤ Q s x) → Fits n t →
      generatorInfo w Q = extractedInfo obs w Q t + residualInfo obs w Q t := by
  intro n
  induction n with
  | zero =>
    intro w Q t hw hQ ht
    cases t with
    | stop a => simp [extractedInfo, residualInfo]
    | read i next => exact False.elim ht
  | succ n ih =>
    intro w Q t hw hQ ht
    cases t with
    | stop a => simp [extractedInfo, residualInfo]
    | read i next =>
      change ∀ a, Fits n (next a) at ht
      change generatorInfo w Q =
        (generatorInfo w (observationRows (obs i) Q) +
          ∑ a, sliceMass (obs i) (mixture w Q) a *
            extractedInfo obs (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)) +
          ∑ a, sliceMass (obs i) (mixture w Q) a *
            residualInfo obs (childWeight (obs i) w Q a) (childRow (obs i) Q a) (next a)
      have hc (a : A) := ih (childWeight (obs i) w Q a) (childRow (obs i) Q a)
        (next a) (child_weight_nonnegative (obs i) w Q hw hQ a)
        (child_row_nonnegative (obs i) Q hQ a) (ht a)
      rw [finite_observation_info_chain (obs i) w Q hw hQ]
      rw [Finset.sum_congr rfl (fun a _ =>
        congrArg (fun z => sliceMass (obs i) (mixture w Q) a * z) (hc a))]
      simp only [mul_add, Finset.sum_add_distrib]
      ring

/-- Every local read's total information splits into the information
about a deterministic coarsening K of the latent and the information
about the latent conditional on K. Applied to the GK label this is
equation (4), in the current posterior. -/
theorem read_component_info_split {K : Type*} [Fintype K] [DecidableEq K]
    (obs : I → X → A) (i : I) (ct : T → K) (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) :
    generatorInfo w (observationRows (obs i) Q) =
      generatorInfo (sliceMass ct w) (coarsenedRows ct w (observationRows (obs i) Q)) +
        ∑ k, sliceMass ct w k *
          generatorInfo (conditionalMass ct w k) (observationRows (obs i) Q) :=
  finite_latent_info_chain ct w (observationRows (obs i) Q) hw
end Tree
end Nightfall.GEv6
