import GEAffineTask

/-! Exact task-posterior cardinality for the finite uniform secret.
The realized transcript fiber is a product of the residual task image
and a single fixed task fiber. No independence of read labels is assumed. -/
namespace Nightfall.PaperVIIAffinePosterior
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

abbrev TaskLeaf (t : Tree K V) (s : Secret K V) :=
  {r : Secret K V // trace t r = trace t s}

abbrev TaskImage (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) := (leafDirections t s).map T

noncomputable def taskResidual (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (r : TaskLeaf t s) : TaskImage t s T :=
  ⟨T r.1-T s,(task_image_iff t s T (T r.1)).mp ⟨r.1,r.2,rfl⟩⟩

noncomputable def taskSection (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (z : TaskImage t s T) : Secret K V :=
  Classical.choose (show ∃ d, d ∈ leafDirections t s ∧ T d = z.1 from z.2)

theorem task_section_direction (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (z : TaskImage t s T) :
    taskSection t s T z ∈ leafDirections t s :=
  (Classical.choose_spec (show ∃ d, d ∈ leafDirections t s ∧ T d = z.1 from z.2)).1

theorem task_section_image (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (z : TaskImage t s T) :
    T (taskSection t s T z) = z.1 :=
  (Classical.choose_spec (show ∃ d, d ∈ leafDirections t s ∧ T d = z.1 from z.2)).2

noncomputable def taskLeafProduct (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) :
    TaskLeaf t s ≃ TaskImage t s T × TaskFiber t s T (T s) := by
  classical
  let F := taskResidual t s T
  let D := taskSection t s T
  have hd (z : TaskImage t s T) := task_section_direction t s T z
  have hD (z : TaskImage t s T) := task_section_image t s T z
  have hzero (r : TaskLeaf t s) : T (r.1-D (F r)) = T s := by
    rw [map_sub,hD]
    change T r.1-(T r.1-T s) = T s
    abel
  have hminus (r : TaskLeaf t s) : trace t (r.1-D (F r)) = trace t s := by
    have h := leaf_shift t s r.1 (-D (F r)) r.2
      ((leafDirections t s).neg_mem (hd (F r)))
    simpa only [sub_eq_add_neg] using h
  let forward (r : TaskLeaf t s) : TaskImage t s T × TaskFiber t s T (T s) :=
    (F r,⟨r.1-D (F r),hminus r,hzero r⟩)
  let back (p : TaskImage t s T × TaskFiber t s T (T s)) : TaskLeaf t s :=
    ⟨p.2.1+D p.1,leaf_shift t s p.2.1 (D p.1) p.2.2.1 (hd p.1)⟩
  have hback (p : TaskImage t s T × TaskFiber t s T (T s)) :
      F (back p) = p.1 := by
    apply Subtype.ext
    change T (p.2.1+D p.1)-T s = p.1.1
    rw [map_add,hD,p.2.2.2]
    abel
  refine ⟨forward,back,?_,?_⟩
  · intro r
    apply Subtype.ext
    change r.1-D (F r)+D (F r) = r.1
    abel
  · intro p
    apply Prod.ext
    · exact hback p
    · apply Subtype.ext
      change p.2.1+D p.1-D (F (back p)) = p.2.1
      rw [hback p]
      abel

theorem task_leaf_cardinality (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) :
    Nat.card (TaskLeaf t s) =
      Nat.card (TaskImage t s T) * Nat.card (TaskFiber t s T (T s)) := by
  rw [Nat.card_congr (taskLeafProduct t s T), Nat.card_prod]

theorem task_leaf_cardinality_any (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y : Y)
    (hy : y-T s ∈ TaskImage t s T) :
    Nat.card (TaskLeaf t s) =
      Nat.card (TaskImage t s T) * Nat.card (TaskFiber t s T y) := by
  have hs : T s-T s ∈ TaskImage t s T := by simp
  rw [task_leaf_cardinality t s T,task_equal_counts t s T (T s) y hs hy]

/-- Under the finite uniform prior, the conditional probability of any
reachable task value is the reciprocal of the residual task-image size. -/
theorem uniform_task_probability (t : Tree K V) (s : Secret K V)
    (T : Secret K V →ₗ[K] Y) (y : Y)
    [Finite (Secret K V)] [Finite Y]
    (hy : y-T s ∈ TaskImage t s T) :
    (Nat.card (TaskFiber t s T y) : ℝ) / Nat.card (TaskLeaf t s) =
      1 / (Nat.card (TaskImage t s T) : ℝ) := by
  obtain ⟨r,hr,hT⟩ := (task_image_iff t s T y).mpr hy
  letI : Nonempty (TaskFiber t s T y) := ⟨⟨r,hr,hT⟩⟩
  have hc : (Nat.card (TaskFiber t s T y) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := TaskFiber t s T y)))
  have hi : (Nat.card (TaskImage t s T) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := TaskImage t s T)))
  rw [task_leaf_cardinality_any t s T y hy,Nat.cast_mul]
  field_simp [hc,hi]

end Nightfall.PaperVIIAffinePosterior
