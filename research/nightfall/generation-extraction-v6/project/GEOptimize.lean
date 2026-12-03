import GEComponent

/-! Section 7.2(g): exact optimization over finite generators.
The permitted component-law family can be the set of product distributions.
The assembly is constructive, including variable latent cardinalities.
The attainment of the component minima and the common-label support condition
are stated explicitly; they are discharged by separate source lemmas for Wyner. -/
namespace Nightfall.GEv6
open Finset Real

section
variable {X K : Type} [Fintype X] [Fintype K] [DecidableEq K]

structure Generator (Allowed : (X → ℝ) → Prop) (nu : X → ℝ) where
  n : ℕ
  w : Fin n → ℝ
  Q : Fin n → X → ℝ
  w_nonneg : ∀ t, 0 ≤ w t
  w_total : ∑ t, w t = 1
  Q_nonneg : ∀ t x, 0 ≤ Q t x
  Q_total : ∀ t, ∑ x, Q t x = 1
  Q_allowed : ∀ t, Allowed (Q t)
  output : mixture w Q = nu

noncomputable def Generator.cost {Allowed : (X → ℝ) → Prop} {nu : X → ℝ}
    (G : Generator Allowed nu) : ℝ := generatorInfo G.w G.Q

theorem conditional_nonneg (c : X → K) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (k : K) (x : X) : 0 ≤ conditionalMass c p k x := by
  unfold conditionalMass
  apply div_nonneg _ (slice_nonneg c p hp k)
  split <;> simp_all

/-- Reindex any finite latent by Fin n without changing the information cost. -/
theorem finite_generator_of_mixture {T : Type} [Fintype T]
    (Allowed : (X → ℝ) → Prop) (nu : X → ℝ)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hQ0 : ∀ t x, 0 ≤ Q t x) (hQ1 : ∀ t, ∑ x, Q t x = 1)
    (hA : ∀ t, Allowed (Q t)) (hout : mixture w Q = nu) :
    ∃ G : Generator Allowed nu, G.cost = generatorInfo w Q := by
  classical
  let e := Fintype.equivFin T
  let w' : Fin (Fintype.card T) → ℝ := fun i => w (e.symm i)
  let Q' : Fin (Fintype.card T) → X → ℝ := fun i => Q (e.symm i)
  have hm : mixture w' Q' = mixture w Q := by
    funext x
    unfold mixture
    exact Equiv.sum_comp e.symm (fun t => w t * Q t x)
  let G : Generator Allowed nu :=
    { n := Fintype.card T
      w := w'
      Q := Q'
      w_nonneg := fun i => hw0 (e.symm i)
      w_total := (Equiv.sum_comp e.symm w).trans hw1
      Q_nonneg := fun i x => hQ0 (e.symm i) x
      Q_total := fun i => hQ1 (e.symm i)
      Q_allowed := fun i => hA (e.symm i)
      output := hm.trans hout }
  refine ⟨G, ?_⟩
  change generatorInfo w' Q' = generatorInfo w Q
  unfold generatorInfo
  rw [hm]
  congr 1
  exact Equiv.sum_comp e.symm (fun t => w t * entropy (Q t))

/-- Component restriction preserves the very same allowed family, since it
only changes latent weights and not the conditional output distributions. -/
noncomputable def restrictGenerator
    (Allowed : (X → ℝ) → Prop) (nu : X → ℝ) (c : X → K)
    (G : Generator Allowed nu) (ct : Fin G.n → K)
    (hs : ∀ t x, G.w t * G.Q t x ≠ 0 → c x = ct t)
    (k : K) (hk : 0 < sliceMass c nu k) :
    Generator Allowed (conditionalMass c nu k) := by
  have hlabel := common_component_law c ct G.w G.Q G.Q_total hs
  rw [G.output] at hlabel
  have hct : 0 < sliceMass ct G.w k := by rw [← hlabel]; exact hk
  refine { n := G.n
           w := conditionalMass ct G.w k
           Q := G.Q
           w_nonneg := fun t => conditional_nonneg ct G.w G.w_nonneg k t
           w_total := conditional_total ct G.w k hct.ne'
           Q_nonneg := G.Q_nonneg
           Q_total := G.Q_total
           Q_allowed := G.Q_allowed
           output := ?_ }
  exact (conditional_component_mixture c ct G.w G.Q G.Q_total hs k).symm.trans
    (congrArg (fun p => conditionalMass c p k) G.output)

theorem generator_cost_split
    (Allowed : (X → ℝ) → Prop) (nu : X → ℝ) (c : X → K)
    (G : Generator Allowed nu) (ct : Fin G.n → K)
    (hs : ∀ t x, G.w t * G.Q t x ≠ 0 → c x = ct t)
    (hk : ∀ k, 0 < sliceMass c nu k) :
    G.cost = entropy (sliceMass c nu) +
      ∑ k, sliceMass c nu k *
        (restrictGenerator Allowed nu c G ct hs k (hk k)).cost := by
  have hlabel := common_component_law c ct G.w G.Q G.Q_total hs
  rw [G.output] at hlabel
  have h := fixed_generator_component_split c ct G.w G.Q
    G.w_nonneg G.Q_nonneg G.Q_total hs
  rw [← hlabel] at h
  change generatorInfo G.w G.Q = entropy (sliceMass c nu) +
    ∑ k, sliceMass c nu k * generatorInfo (conditionalMass ct G.w k) G.Q
  exact h

/-- Total component mass is total source mass. -/
theorem slice_mass_total (c : X → K) (nu : X → ℝ) :
    (∑ k, sliceMass c nu k) = ∑ x, nu x := by
  classical
  unfold sliceMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [eq_comm]

/-- Construct an admissible generator by disjoint union of the component
latents. This is the upper-bound direction of the Wyner split. -/
theorem assemble_generators
    (Allowed : (X → ℝ) → Prop) (nu : X → ℝ) (c : X → K)
    (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1)
    (G : ∀ k, Generator Allowed (conditionalMass c nu k)) :
    ∃ H : Generator Allowed nu,
      H.cost = entropy (sliceMass c nu) + ∑ k, sliceMass c nu k * (G k).cost := by
  classical
  let T := Σ k : K, Fin (G k).n
  let w : T → ℝ := fun t => sliceMass c nu t.1 * (G t.1).w t.2
  let Q : T → X → ℝ := fun t => (G t.1).Q t.2
  have hw0 : ∀ t, 0 ≤ w t := fun t =>
    mul_nonneg (slice_nonneg c nu hnu t.1) ((G t.1).w_nonneg t.2)
  have hw1 : ∑ t, w t = 1 := by
    dsimp [w, T]
    rw [Fintype.sum_sigma' (fun (k : K) (t : Fin (G k).n) => sliceMass c nu k * (G k).w t)]
    change (∑ k : K, ∑ t : Fin (G k).n, sliceMass c nu k * (G k).w t) = 1
    simp only [← Finset.mul_sum, Generator.w_total, mul_one]
    rw [slice_mass_total, hnu1]
  have hQ0 : ∀ t x, 0 ≤ Q t x := fun t => (G t.1).Q_nonneg t.2
  have hQ1 : ∀ t, ∑ x, Q t x = 1 := fun t => (G t.1).Q_total t.2
  have hA : ∀ t, Allowed (Q t) := fun t => (G t.1).Q_allowed t.2
  have hout : mixture w Q = nu := by
    funext x
    unfold mixture
    dsimp [w, Q, T]
    rw [Fintype.sum_sigma' (fun (k : K) (t : Fin (G k).n) =>
      (sliceMass c nu k * (G k).w t) * (G k).Q t x)]
    change (∑ k : K, ∑ t : Fin (G k).n,
      (sliceMass c nu k * (G k).w t) * (G k).Q t x) = nu x
    simp only [mul_assoc, ← Finset.mul_sum]
    change (∑ k : K, sliceMass c nu k * mixture (G k).w (G k).Q x) = nu x
    simp only [Generator.output, slice_times_conditional c nu hnu]
    simp [eq_comm]
  have hcost : generatorInfo w Q =
      entropy (sliceMass c nu) + ∑ k, sliceMass c nu k * (G k).cost := by
    have hE := entropy_coarsening c nu hnu
    have hsum : (∑ t, w t * entropy (Q t)) =
        ∑ k : K, sliceMass c nu k * (∑ t, (G k).w t * entropy ((G k).Q t)) := by
      dsimp [w, Q, T]
      rw [Fintype.sum_sigma' (fun (k : K) (t : Fin (G k).n) =>
        (sliceMass c nu k * (G k).w t) * entropy ((G k).Q t))]
      change (∑ k : K, ∑ t : Fin (G k).n,
        (sliceMass c nu k * (G k).w t) * entropy ((G k).Q t)) = _
      simp only [mul_assoc, Finset.mul_sum]
    unfold generatorInfo
    rw [hout, hsum, hE]
    simp only [Generator.cost, generatorInfo, Generator.output, mul_sub, Finset.sum_sub_distrib]
    ring
  obtain ⟨H, hH⟩ := finite_generator_of_mixture Allowed nu w Q hw0 hw1 hQ0 hQ1 hA hout
  exact ⟨H, hH.trans hcost⟩

/-- Exact optimized identity, in nats, once the permitted-law family forces
the common label on every positive latent and each component has an optimal
finite generator. The optimizing joint generator is constructed, not assumed.
Only positive-mass component labels are used. -/
theorem optimized_component_minimum
    (Allowed : (X → ℝ) → Prop) (nu : X → ℝ) (c : X → K)
    (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1)
    (hk : ∀ k, 0 < sliceMass c nu k)
    (hcommon : ∀ G : Generator Allowed nu, ∃ ct : Fin G.n → K,
      ∀ t x, G.w t * G.Q t x ≠ 0 → c x = ct t)
    (G : ∀ k, Generator Allowed (conditionalMass c nu k))
    (hmin : ∀ k (H : Generator Allowed (conditionalMass c nu k)), (G k).cost ≤ H.cost) :
    IsLeast {v : ℝ | ∃ H : Generator Allowed nu, H.cost = v}
      (entropy (sliceMass c nu) + ∑ k, sliceMass c nu k * (G k).cost) := by
  constructor
  · exact assemble_generators Allowed nu c hnu hnu1 G
  · intro v hv
    obtain ⟨H, rfl⟩ := hv
    obtain ⟨ct, hs⟩ := hcommon H
    rw [generator_cost_split Allowed nu c H ct hs hk]
    apply add_le_add_right
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (hmin k (restrictGenerator Allowed nu c H ct hs k (hk k))) (hk k).le
end
end Nightfall.GEv6
