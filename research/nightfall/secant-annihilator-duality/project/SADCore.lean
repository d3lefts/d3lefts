import Mathlib

/-!
# Secant–annihilator duality: abstract core

A hidden object `x : X` is *lifted* into a vector space `V` (`lift : X → V`) so that the
observation interface becomes a linear map `O : V →ₗ[K] W`. A task is any map `task : X → Y`.

* The **annihilator** of the interface is `ker O`: the directions no observation sees.
* The **secant set** of the task is the set of differences `lift x - lift y` of objects with
  different task values.

`determines_iff_annihilator_secant`: the interface determines the task exactly when the
annihilator and the secant set are disjoint. A point of the intersection is precisely a
sharpness witness: two objects that look identical to the interface but differ on the task.

`GradedInterface` treats an increasing family of interfaces (marginal order, number of readings,
number of probes). The determination threshold is the least level whose annihilator clears the
secant set, and every lower level has an explicit witness.

The exact abstract statement is classical linear algebra (compare the null-space property in
compressed sensing, lifted phase-retrieval injectivity, and quantum tomography under prior
information). NIGHTFALL instances are the content: each one computes a specific
annihilator–secant intersection. See `../STATEMENT.md`.
-/

namespace Nightfall.SecantAnnihilator

variable {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Differences of lifted objects with different task values. -/
def secant (lift : X → V) (task : X → Y) : Set V :=
  {v | ∃ x y, task x ≠ task y ∧ v = lift x - lift y}

/-- The interface `O` determines the task: equal observations force equal task values. -/
def Determines (O : V →ₗ[K] W) (lift : X → V) (task : X → Y) : Prop :=
  ∀ x y, O (lift x) = O (lift y) → task x = task y

/-- **Secant–annihilator duality (exact form).** -/
theorem determines_iff_annihilator_secant (O : V →ₗ[K] W) (lift : X → V) (task : X → Y) :
    Determines O lift task ↔ (LinearMap.ker O : Set V) ∩ secant lift task = ∅ := by
  constructor
  · intro h
    ext v
    simp only [Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro hv ⟨x, y, hxy, rfl⟩
    rw [map_sub, sub_eq_zero] at hv
    exact hxy (h x y hv)
  · intro h x y hxy
    by_contra hne
    have hmem : lift x - lift y ∈ (LinearMap.ker O : Set V) ∩ secant lift task := by
      refine ⟨?_, x, y, hne, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hxy, sub_self]
    rw [h] at hmem
    simp at hmem

/-- Determination is the same as factoring the task through the observations. -/
theorem determines_iff_factors [Nonempty Y] (O : V →ₗ[K] W) (lift : X → V) (task : X → Y) :
    Determines O lift task ↔ ∃ g : W → Y, ∀ x, task x = g (O (lift x)) := by
  classical
  constructor
  · intro h
    refine ⟨fun w => if hw : ∃ x, O (lift x) = w then task hw.choose
      else Classical.ofNonempty, ?_⟩
    intro x
    have hw : ∃ x', O (lift x') = O (lift x) := ⟨x, rfl⟩
    dsimp only
    rw [dif_pos hw]
    exact (h _ _ hw.choose_spec).symm
  · rintro ⟨g, hg⟩ x y hxy
    rw [hg x, hg y, hxy]

/-- A failure of determination is witnessed by two task-distinct objects with identical
observations, i.e. by a point of the annihilator inside the secant set. -/
theorem not_determines_iff_witness (O : V →ₗ[K] W) (lift : X → V) (task : X → Y) :
    ¬ Determines O lift task ↔
      ∃ x y, task x ≠ task y ∧ lift x - lift y ∈ LinearMap.ker O := by
  constructor
  · intro h
    unfold Determines at h
    push_neg at h
    obtain ⟨x, y, hxy, hne⟩ := h
    exact ⟨x, y, hne, by rw [LinearMap.mem_ker, map_sub, hxy, sub_self]⟩
  · rintro ⟨x, y, hne, hk⟩ h
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hk
    exact hne (h x y hk)

/-! ## Graded interfaces and thresholds -/

/-- A graded interface, described by its annihilators: level `k` sees everything outside
`ann k`, and higher levels see more (`ann` is antitone). -/
structure GradedInterface (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  ann : ℕ → Submodule K V
  antitone : Antitone ann

/-- Level `k` determines the task. -/
def DeterminedAt (G : GradedInterface K V) (lift : X → V) (task : X → Y) (k : ℕ) : Prop :=
  (G.ann k : Set V) ∩ secant lift task = ∅

/-- Determination is inherited upward. -/
theorem DeterminedAt.mono (G : GradedInterface K V) {lift : X → V} {task : X → Y}
    {k k' : ℕ} (hk : DeterminedAt G lift task k) (hkk' : k ≤ k') :
    DeterminedAt G lift task k' := by
  unfold DeterminedAt at *
  apply Set.eq_empty_of_subset_empty
  intro v hv
  have hsub : (G.ann k' : Set V) ⊆ G.ann k := fun w hw => G.antitone hkk' hw
  rw [← hk]
  exact ⟨hsub hv.1, hv.2⟩

/-- Below the threshold there is always an explicit witness pair. -/
theorem witness_of_not_determinedAt (G : GradedInterface K V) {lift : X → V}
    {task : X → Y} {k : ℕ} (hk : ¬ DeterminedAt G lift task k) :
    ∃ x y, task x ≠ task y ∧ lift x - lift y ∈ G.ann k := by
  unfold DeterminedAt at hk
  obtain ⟨v, hvA, x, y, hne, rfl⟩ := Set.nonempty_iff_ne_empty.mpr hk
  exact ⟨x, y, hne, hvA⟩

/-- The determination threshold: the least level that determines the task, if any. -/
noncomputable def threshold (G : GradedInterface K V) (lift : X → V) (task : X → Y) : ℕ :=
  sInf {k | DeterminedAt G lift task k}

/-- The threshold is sharp: if some level determines the task, the threshold level does, and
every strictly lower level has a witness. -/
theorem threshold_sharp (G : GradedInterface K V) {lift : X → V} {task : X → Y}
    (hex : ∃ k, DeterminedAt G lift task k) :
    DeterminedAt G lift task (threshold G lift task) ∧
      ∀ k < threshold G lift task,
        ∃ x y, task x ≠ task y ∧ lift x - lift y ∈ G.ann k := by
  refine ⟨Nat.sInf_mem (s := {k | DeterminedAt G lift task k}) hex, fun k hk => witness_of_not_determinedAt G ?_⟩
  exact fun hdet => absurd (Nat.sInf_le hdet) (not_le.mpr hk)

end Nightfall.SecantAnnihilator
