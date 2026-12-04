import GEAffinePosterior

/-! General task posterior on a genuinely adaptive affine leaf.
The task is any linear map on secrets; in particular it can be restriction
to a subspace. Every reachable task value has exactly the same number
of antecedents, with no disjointness hypothesis. -/
namespace Nightfall.PaperVIIAffinePosterior
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

def spanDirections (W : Submodule K V) : Submodule K (Secret K V) where
  carrier := {d | W ≤ d.ker}
  zero_mem' := by
    intro x hx
    simp
  add_mem' := by
    intro a b ha hb x hx
    have h1 := LinearMap.mem_ker.mp (ha hx)
    have h2 := LinearMap.mem_ker.mp (hb hx)
    apply LinearMap.mem_ker.mpr
    change a x + b x = 0
    rw [h1, h2, add_zero]
  smul_mem' := by
    intro c a ha x hx
    have h := LinearMap.mem_ker.mp (ha hx)
    apply LinearMap.mem_ker.mpr
    change c • a x = 0
    rw [h, smul_zero]

def leafDirections (t : Tree K V) (s : Secret K V) : Submodule K (Secret K V) :=
  spanDirections (pathSpan t s)

theorem leaf_direction_iff (t : Tree K V) (s r : Secret K V) :
    trace t r = trace t s ↔ r-s ∈ leafDirections t s :=
  trace_eq_iff_annihilator t s r

theorem leaf_shift (t : Tree K V) (s r d : Secret K V)
    (hr : trace t r = trace t s) (hd : d ∈ leafDirections t s) :
    trace t (r+d) = trace t s := by
  apply (leaf_direction_iff t s (r+d)).mpr
  have h := (leaf_direction_iff t s r).mp hr
  have he : r+d-s = (r-s)+d := by abel
  rw [he]
  exact (leafDirections t s).add_mem h hd

/-- Exact affine task image: the uncertainty depends on the realized
path span and not on its answers. -/
theorem task_image_iff (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y : Y) :
    (∃ r, trace t r = trace t s ∧ T r = y) ↔
      y-T s ∈ (leafDirections t s).map T := by
  constructor
  · rintro ⟨r,hr,hy⟩
    refine ⟨r-s,(leaf_direction_iff t s r).mp hr,?_⟩
    rw [map_sub, hy]
  · rintro ⟨d,hd,he⟩
    refine ⟨s+d,leaf_shift t s s d rfl hd,?_⟩
    rw [map_add, he]
    abel

abbrev TaskFiber (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y : Y) :=
  {r : Secret K V // trace t r = trace t s ∧ T r = y}

/-- Translation bijection between two reachable task fibers. -/
noncomputable def taskFiberEquiv (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y z : Y)
    (hy : y-T s ∈ (leafDirections t s).map T)
    (hz : z-T s ∈ (leafDirections t s).map T) :
    TaskFiber t s T y ≃ TaskFiber t s T z := by
  classical
  have he : z-y ∈ (leafDirections t s).map T := by
    have h := ((leafDirections t s).map T).sub_mem hz hy
    have h' : z-T s-(y-T s) = z-y := by abel
    rwa [h'] at h
  let d := Classical.choose he
  have hd := (Classical.choose_spec he).1
  have hT := (Classical.choose_spec he).2
  refine {
    toFun := fun r => ⟨r.1+d,leaf_shift t s r.1 d r.2.1 hd,?_⟩
    invFun := fun r => ⟨r.1-d,?_,?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [map_add,r.2.2,hT]
    abel
  · have h := leaf_shift t s r.1 (-d) r.2.1 ((leafDirections t s).neg_mem hd)
    simpa only [sub_eq_add_neg] using h
  · rw [map_sub,r.2.2,hT]
    abel
  · intro r
    apply Subtype.ext
    simp
  · intro r
    apply Subtype.ext
    simp

theorem task_equal_counts (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y z : Y)
    (hy : y-T s ∈ (leafDirections t s).map T)
    (hz : z-T s ∈ (leafDirections t s).map T) :
    Nat.card (TaskFiber t s T y) = Nat.card (TaskFiber t s T z) :=
  Nat.card_congr (taskFiberEquiv t s T y z hy hz)

/-- Restriction of a general task to the posterior direction space is
the precise residual task ambiguity. Larger read spans can only reduce it. -/
theorem residual_task_monotone (T : Secret K V →ₗ[K] Y)
    (W U : Submodule K V) (hWU : W ≤ U) :
    (spanDirections U).map T ≤ (spanDirections W).map T := by
  rintro y ⟨d,hd,rfl⟩
  refine ⟨d,?_,rfl⟩
  change W ≤ d.ker
  change U ≤ d.ker at hd
  exact hWU.trans hd

end Nightfall.PaperVIIAffinePosterior
