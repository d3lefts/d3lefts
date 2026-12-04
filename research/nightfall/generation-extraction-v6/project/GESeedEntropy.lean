import GEComponent
import GECompressedCenter

/-! §8.1 seed entropy. A seed deterministically fixes its initial state.
Free conditional randomness selects a terminal state in its reachable class.
The reachability relation models finite paths, not bounded runtime. -/
namespace Nightfall.GEv6.SeedEntropy
open Finset Nightfall.GEv6

section Generic
variable {X K T : Type*} [Fintype X] [Fintype K] [Fintype T] [DecidableEq K]

/-- The component of the initial state determines the component of every
positive-probability terminal state; thus its entropy is charged to the seed. -/
theorem seed_entropy_lower (c : X → K) (init : T → X)
    (w : T → ℝ) (Q : T → X → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → c x = c (init t)) :
    entropy (sliceMass c (mixture w Q)) ≤ entropy w := by
  rw [common_component_law c (c ∘ init) w Q hQ hs]
  -- The shared quotient helper is restricted to Type 0; use the
  -- universe-polymorphic coarsening identity directly here.
  rw [entropy_coarsening (c ∘ init) w hw]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : sliceMass (c ∘ init) w j = 0
  · rw [hj, zero_mul]
  · have hmass := slice_nonneg (c ∘ init) w hw j
    apply mul_nonneg hmass
    unfold entropy
    apply Finset.sum_nonneg
    intro t _
    have hnon (u : T) : 0 ≤ conditionalMass (c ∘ init) w j u := by
      unfold conditionalMass
      apply div_nonneg _ hmass
      split <;> simp_all
    apply Real.negMulLog_nonneg (hnon t)
    have hle := Finset.single_le_sum (fun u (_ : u ∈ (univ : Finset T)) => hnon u)
      (mem_univ t)
    rwa [conditional_total (c ∘ init) w j hj] at hle

/-- Conditional laws on the actual nonempty positive-mass fibers, and
their mixture reconstructs the target law pointwise. -/
theorem component_seed_mixture (c : X → K) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    mixture (sliceMass c p) (conditionalMass c p) = p := by
  classical
  funext x
  unfold mixture
  simp_rw [slice_times_conditional c p hp]
  rw [Finset.sum_eq_single (c x)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Every component mass is positive when each state has positive mass
and the label map is onto its actual component set. -/
theorem component_seed_positive (c : X → K) (hc : Function.Surjective c)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (k : K) :
    0 < sliceMass c p k := by
  classical
  obtain ⟨x,hx⟩ := hc k
  have hle : (if c x = k then p x else 0) ≤ sliceMass c p k := by
    unfold sliceMass
    have hnon (y : X) : 0 ≤ (if c y = k then p y else 0) := by
      by_cases hy : c y = k
      · rw [if_pos hy]
        exact (hp y).le
      · rw [if_neg hy]
    exact Finset.single_le_sum (fun y _ => hnon y) (mem_univ x)
  rw [if_pos hx] at hle
  exact (hp x).trans_le hle

/-- Exact attainment with a deterministic representative per component,
fresh conditional randomness, and a reachable target. -/
theorem component_seed_attains (c : X → K) (hc : Function.Surjective c)
    (R : X → X → Prop) (hR : ∀ x y, R x y ↔ c x = c y)
    (p : X → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) :
    ∃ init : K → X, ∃ w : K → ℝ, ∃ Q : K → X → ℝ,
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k x, 0 ≤ Q k x) ∧ (∀ k, ∑ x, Q k x = 1) ∧
      mixture w Q = p ∧
      (∀ k x, w k * Q k x ≠ 0 → R (init k) x) ∧
      entropy w = entropy (sliceMass c p) := by
  classical
  let init : K → X := fun k => Classical.choose (hc k)
  have hi (k : K) : c (init k) = k := Classical.choose_spec (hc k)
  let w := sliceMass c p
  let Q := conditionalMass c p
  have hw (k : K) : 0 < w k := component_seed_positive c hc p hp k
  have hmix : mixture w Q = p := component_seed_mixture c p (fun x => (hp x).le)
  have hQ1 (k : K) : ∑ x, Q k x = 1 := conditional_total c p k (hw k).ne'
  have hw1 : ∑ k, w k = 1 := by
    have h : (∑ x, mixture w Q x) = ∑ k, w k := by
      unfold mixture
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,hQ1,mul_one]
    rw [hmix,hp1] at h
    exact h.symm
  refine ⟨init,w,Q,fun k => (hw k).le,hw1,?_,hQ1,hmix,?_,rfl⟩
  · intro k x
    unfold Q conditionalMass
    exact div_nonneg (by split <;> simp_all [le_of_lt (hp x)]) (hw k).le
  · intro k x h
    apply (hR _ _).2
    rw [hi]
    by_contra hn
    have hne : c x ≠ k := Ne.symm hn
    apply h
    simp [Q,conditionalMass,hne]

end Generic

section Actual
open Nightfall.GEv6.CompressedCenter Nightfall.GEv6.SupportCommon
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable (Ω : Finset (∀ i, A i)) (k : ℕ)

noncomputable def componentFinset (a : Pt Ω) : Finset (Pt Ω) := by
  classical
  exact univ.filter (fun b => Reach Ω k a b)

theorem componentFinset_eq_iff (a b : Pt Ω) :
    componentFinset Ω k a = componentFinset Ω k b ↔ Reach Ω k a b := by
  classical
  constructor
  · intro h
    have hb : b ∈ componentFinset Ω k b := by
      simp [componentFinset,show Reach Ω k b b from Relation.ReflTransGen.refl]
    rw [← h] at hb
    simpa only [componentFinset,Finset.mem_filter,Finset.mem_univ,true_and] using hb
  · intro h
    ext z
    simp only [componentFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun hz => (SupportCommon.reach_symm h).trans hz,fun hz => h.trans hz⟩

noncomputable abbrev Component := Set.range (componentFinset Ω k)

noncomputable def componentMap (a : Pt Ω) : Component Ω k :=
  ⟨componentFinset Ω k a,⟨a,rfl⟩⟩

theorem componentMap_surjective : Function.Surjective (componentMap Ω k) := by
  rintro ⟨s,⟨a,ha⟩⟩
  exact ⟨a,Subtype.ext ha⟩

theorem reach_iff_componentMap (a b : Pt Ω) :
    Reach Ω k a b ↔ componentMap Ω k a = componentMap Ω k b := by
  rw [← componentFinset_eq_iff Ω k a b]
  constructor
  · intro h
    apply Subtype.ext
    change componentFinset Ω k a = componentFinset Ω k b
    exact h
  · intro h
    exact congrArg (fun z : Component Ω k => z.val) h

noncomputable instance componentFintype : Fintype (Component Ω k) := by
  classical
  exact Fintype.ofFinite _

/-- The actual component label gives a lower bound for every finite seed
law and support-preserving transition kernel. The seed initializes a
deterministic point, and reachability is the actual local-move graph. -/
theorem local_seed_entropy_lower {T : Type*} [Fintype T]
    (init : T → Pt Ω) (w : T → ℝ) (Q : T → Pt Ω → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hQ : ∀ t, ∑ x, Q t x = 1)
    (hs : ∀ t x, w t * Q t x ≠ 0 → Reach Ω k (init t) x) :
    entropy (sliceMass (componentMap Ω k) (mixture w Q)) / Real.log 2 ≤
      entropy w / Real.log 2 := by
  classical
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply seed_entropy_lower (componentMap Ω k) init w Q hw hQ
  intro t x h
  exact ((reach_iff_componentMap Ω k (init t) x).mp (hs t x h)).symm

/-- Exact attainment, measured in bits, with the actual component as
seed and a deterministic starting point in each component. -/
theorem local_seed_entropy_attains (p : Pt Ω → ℝ)
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) :
    ∃ init : Component Ω k → Pt Ω,
      ∃ w : Component Ω k → ℝ, ∃ Q : Component Ω k → Pt Ω → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ j x, 0 ≤ Q j x) ∧ (∀ j, ∑ x, Q j x = 1) ∧
      mixture w Q = p ∧
      (∀ j x, w j * Q j x ≠ 0 → Reach Ω k (init j) x) ∧
      entropy w / Real.log 2 =
        entropy (sliceMass (componentMap Ω k) p) / Real.log 2 := by
  classical
  obtain ⟨init,w,Q,hw,hw1,hQ,hQ1,hmix,hs,hE⟩ :=
    component_seed_attains (componentMap Ω k) (componentMap_surjective Ω k)
      (Reach Ω k) (reach_iff_componentMap Ω k) p hp hp1
  exact ⟨init,w,Q,hw,hw1,hQ,hQ1,hmix,hs,by rw [hE]⟩

end Actual
end Nightfall.GEv6.SeedEntropy
