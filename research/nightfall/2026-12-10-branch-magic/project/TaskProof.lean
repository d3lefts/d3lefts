import TaskStatements

namespace BranchMagic

private theorem finite_smooth_continuous {X : Type} [TopologicalSpace X]
    {n : ℕ} {T : X → Fin n → ℝ} (h : FiniteSmooth X n T) :
    Continuous T := by
  induction h with
  | zero T =>
    apply continuous_pi
    intro i
    exact Fin.elim0 i
  | @step n T h sel hc ih =>
    have hh : Continuous (fun x : X => (⟨T x, ⟨x,rfl⟩⟩ : Set.range T)) :=
      ih.subtype_mk _
    have hs := hc.comp hh
    have hr : Continuous (fun x : X => sel ⟨T x, ⟨x,rfl⟩⟩ x) :=
      continuous_eval.comp (hs.prodMk continuous_id)
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hr
    · have hj : Continuous (fun x : X => T x j) := (continuous_apply j).comp ih
      simpa only [Fin.cons_succ] using hj

private theorem continuous_finite_smooth {X : Type} [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) : ∀ T : X → Fin n → ℝ, Continuous T → FiniteSmooth X n T := by
  induction n with
  | zero =>
    intro T h
    exact .zero T
  | succ n ih =>
    intro T h
    let R : X → Fin n → ℝ := fun x i => T x i.succ
    have hR : Continuous R := continuous_pi (fun i => (continuous_apply i.succ).comp h)
    let f : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => T x 0, (continuous_apply 0).comp h⟩
    have hs : FiniteSmooth X (n+1) (fun x => Fin.cons (f x) (R x)) :=
      .step (ih R hR) (fun _ => f) continuous_const
    have he : (fun x => Fin.cons (f x) (R x)) = T := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [f]
      · simp [R]
    exact he ▸ hs

theorem finite_smooth_exact : finiteSmoothExact := by
  intro X inst instC n T
  exact ⟨finite_smooth_continuous, continuous_finite_smooth n T⟩

theorem smooth_task_loss : smoothTaskLoss := by
  intro X Y inst instC n loss
  have he : SmoothLossBounds n loss = FixedLossBounds n loss := by
    ext e
    change (∃ (T : X → Fin n → ℝ) (decode : (Fin n → ℝ) → Y), FiniteSmooth X n T ∧ ∀ x, loss x (decode (T x)) ≤ e) ↔
      (∃ (T : X → Fin n → ℝ) (decode : (Fin n → ℝ) → Y), Continuous T ∧ ∀ x, loss x (decode (T x)) ≤ e)
    constructor
    · rintro ⟨T,d,h,hb⟩
      exact ⟨T,d,finite_smooth_continuous h,hb⟩
    · rintro ⟨T,d,h,hb⟩
      exact ⟨T,d,continuous_finite_smooth n T h,hb⟩
  exact ⟨he,congrArg sInf he⟩

theorem smooth_task_exact : smoothTaskExact := by
  classical
  intro X Y inst instC instY n task
  constructor
  · rintro ⟨T,d,h,he⟩
    refine ⟨T,finite_smooth_continuous h,?_⟩
    intro x z hxz
    rw [← he x, ← he z, hxz]
  · rintro ⟨T,h,hf⟩
    let d : (Fin n → ℝ) → Y := fun a =>
      if ha : ∃ x : X, T x = a then task (Classical.choose ha)
      else Classical.choice instY
    refine ⟨T,d,continuous_finite_smooth n T h,?_⟩
    intro x
    have hx : ∃ z : X, T z = T x := ⟨x,rfl⟩
    dsimp only [d]
    rw [dif_pos hx]
    exact hf _ _ (Classical.choose_spec hx)

theorem fibre_loss_bounds : fibreLossBounds := by
  classical
  intro X Y instY n T loss e
  constructor
  · rintro ⟨d,h⟩ a _
    exact ⟨d a, fun x hx => hx ▸ h x⟩
  · intro h
    let d : (Fin n → ℝ) → Y := fun a =>
      if ha : a ∈ Set.range T then Classical.choose (h a ha)
      else Classical.choice instY
    refine ⟨d,?_⟩
    intro x
    have hx : T x ∈ Set.range T := ⟨x,rfl⟩
    dsimp only [d]
    rw [dif_pos hx]
    exact Classical.choose_spec (h (T x) hx) x rfl

theorem signed_merge : signedMerge := by
  intro a b
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

end BranchMagic
