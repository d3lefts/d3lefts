import GSPClosure

namespace Nightfall.GSP.Predictive

open Nightfall.GSP.Linear
open scoped BigOperators

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

def injectBlock (i : I) : X i →ₗ[K] Plant X where
  toFun x := Function.update (0 : Plant X) i x
  map_add' := by
    intro x y
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  map_smul' := by
    intro a x
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]

def readBlock (i : I) : Plant X →ₗ[K] X i where
  toFun x := x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def globalMode {A : Type} (M : A → (i j : I) → X j →ₗ[K] X i)
    (a : A) : Plant X →ₗ[K] Plant X where
  toFun x i := ∑ j, M a i j (x j)
  map_add' := by
    intro x y
    funext i
    simp [map_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext i
    simp [map_smul,Finset.smul_sum]

theorem step_difference {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    (a : A) (x y : Plant X) :
    networkStep M offset a x-networkStep M offset a y =
      globalMode M a (x-y) := by
  funext i
  simp only [Pi.sub_apply,networkStep,globalMode,LinearMap.coe_mk,
    AddHom.coe_mk,map_sub,Finset.sum_sub_distrib]
  abel

def wordLinear {A : Type} (M : A → (i j : I) → X j →ₗ[K] X i) :
    List A → Plant X →ₗ[K] Plant X
  | [] => LinearMap.id
  | a::w => (wordLinear M w).comp (globalMode M a)

theorem word_difference {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    (w : List A) (x y : Plant X) :
    run (networkStep M offset) w x-run (networkStep M offset) w y =
      wordLinear M w (x-y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    change run (networkStep M offset) w (networkStep M offset a x) -
      run (networkStep M offset) w (networkStep M offset a y) =
        wordLinear M w (globalMode M a (x-y))
    rw [ih,step_difference]

/-- Actual predictive span of all finite controlled output word rows. -/
def wordRows {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) :
    Set (Plant X →ₗ[K] K) :=
  {f | ∃ (i : I) (g : X i →ₗ[K] K), g∈C i ∧
    ∃ w : List A, f=(g.comp (readBlock i)).comp (wordLinear M w)}

noncomputable def predictRows {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) :
    Submodule K (Plant X →ₗ[K] K) :=
  Submodule.span K (wordRows C M)

def record (C : DualTuple K X) (x : Plant X) :
    (i : I) → (C i →ₗ[K] K) :=
  fun i => rowEvalMap (C i) (x i)

theorem trace_iff_annihilator {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (x y : Plant X) :
    TraceEq (networkStep M offset) (record C) x y ↔
      x-y∈nullRows (predictRows C M) := by
  constructor
  · intro h f hf
    -- The target is the kernel of evaluation at x-y. It is a subspace.
    let Z : Submodule K (Plant X →ₗ[K] K) :=
      LinearMap.ker
        ({ toFun := fun g => g (x-y)
           map_add' := by intros; rfl
           map_smul' := by intros; rfl } : (Plant X →ₗ[K] K) →ₗ[K] K)
    have hs : predictRows C M ≤ Z := by
      apply Submodule.span_le.mpr
      rintro g ⟨i,f,hf,w,rfl⟩
      change f (wordLinear M w (x-y) i)=0
      have he := DFunLike.congr_fun (congrFun (h w) i) ⟨f,hf⟩
      change f (run (networkStep M offset) w x i) =
        f (run (networkStep M offset) w y i) at he
      rw [← word_difference M offset w x y]
      change f (run (networkStep M offset) w x i -
        run (networkStep M offset) w y i)=0
      rw [map_sub,he,sub_self]
    exact hs hf
  · intro h w
    funext i
    ext f
    have hf : (f.val.comp (readBlock i)).comp (wordLinear M w)∈predictRows C M :=
      Submodule.subset_span ⟨i,f.val,f.property,w,rfl⟩
    have hz := h _ hf
    change f.val (wordLinear M w (x-y) i)=0 at hz
    rw [← word_difference M offset w x y] at hz
    change f.val (run (networkStep M offset) w x i -
      run (networkStep M offset) w y i)=0 at hz
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

theorem rowEval_eq_iff {Y : Type} [AddCommGroup Y] [Module K Y]
    (V : Submodule K (Y →ₗ[K] K)) (x y : Y) :
    rowEvalMap V x=rowEvalMap V y ↔ x-y∈nullRows V := by
  rw [← rowEvalMap_ker]
  change _ ↔ rowEvalMap V (x-y)=0
  rw [map_sub,sub_eq_zero]

theorem trace_iff_central_label {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (x y : Plant X) :
    TraceEq (networkStep M offset) (record C) x y ↔
      rowEvalMap (predictRows C M) x=rowEvalMap (predictRows C M) y := by
  rw [trace_iff_annihilator,rowEval_eq_iff]

def restrictMap (i : I) : (Plant X →ₗ[K] K) →ₗ[K] (X i →ₗ[K] K) where
  toFun f := f.comp (injectBlock i)
  map_add' := by intro f g; ext x; rfl
  map_smul' := by intro a f; ext x; rfl

noncomputable def localRows {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (i : I) :
    Submodule K (X i →ₗ[K] K) :=
  (predictRows C M).map (restrictMap i)

theorem update_difference (b : Plant X) (i : I) (u v : X i) :
    Function.update b i u-Function.update b i v=injectBlock (K := K) i (u-v) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [injectBlock]
  · simp [injectBlock,Function.update_of_ne hj]

/-- Exact identification of local contextual classes with cosets of
the annihilator of the restricted global predictive row space. -/
theorem context_iff_local_label {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (i : I) (u v : X i) :
    ContextEq (TraceEq (networkStep M offset) (record C)) i u v ↔
      rowEvalMap (localRows C M i) u=rowEvalMap (localRows C M i) v := by
  rw [rowEval_eq_iff]
  constructor
  · intro h g hg
    have hz := (trace_iff_annihilator C M offset _ _).mp (h 0)
    rw [update_difference (K := K)] at hz
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hg
    exact hz f hf
  · intro h b
    apply (trace_iff_annihilator C M offset _ _).mpr
    rw [update_difference (K := K)]
    intro f hf
    exact h (restrictMap i f) (Submodule.mem_map.mpr ⟨f,hf,rfl⟩)

/-- No lower bound is conditional on assuming linear encoders. A full
trace generator can be any function of the encoded tuple. -/
theorem predictive_encoder_factors {A : Type} {Z : I → Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : (i : I) → X i → Z i)
    (predict : Plant Z → List A → ((i : I) → (C i →ₗ[K] K)))
    (h : ∀ x w, predict (fun i => e i (x i)) w =
      record C (run (networkStep M offset) w x)) :
    ∀ i u v, e i u=e i v →
      rowEvalMap (localRows C M i) u=rowEvalMap (localRows C M i) v := by
  intro i u v he
  apply (context_iff_local_label C M offset i u v).mp
  intro b w
  rw [← h,← h]
  congr 1
  funext j
  by_cases hj : j=i
  · subst j; simpa using he
  · simp [Function.update_of_ne hj]

/-- A section of each surjective local linear label map gives a graph-
preserving weak replacement. Context equivalence, not preservation of
the intermediate encoded microscopic state, is what makes it correct. -/
theorem weak_linear_realization {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (rep : (i : I) → (localRows C M i →ₗ[K] K) → X i)
    (hrep : ∀ i z, rowEvalMap (localRows C M i) (rep i z)=z) :
    ∀ w x, weakOut (record C) rep
      (run (weakStep (networkStep M offset)
        (fun i => rowEvalMap (localRows C M i)) rep) w
        (fun i => rowEvalMap (localRows C M i) (x i))) =
      record C (run (networkStep M offset) w x) := by
  apply weak_trace
  intro x
  apply context_product I X _ (trace_equivalence _ _)
  intro i
  exact (context_iff_local_label C M offset i _ _).mpr (hrep i _).symm

/-- All record outputs under all words factor through the central
predictive label, with equality of fibers in both directions. -/
theorem central_label_minimal {A Z : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : Plant X → Z) (he : Function.Surjective e)
    (predict : Z → List A → ((i : I) → (C i →ₗ[K] K)))
    (h : ∀ x w, predict (e x) w=record C (run (networkStep M offset) w x))
    [Fintype Z] [Fintype (LinearMap.range (rowEvalMap (predictRows C M)))] :
    Fintype.card (LinearMap.range (rowEvalMap (predictRows C M))) ≤ Fintype.card Z := by
  apply range_card_le _ e he
  intro x y hxy
  apply (trace_iff_central_label C M offset x y).mp
  intro w
  rw [←h,←h,hxy]

/-- Strong simultaneous edge message converse for the concrete
linear evaluation target. Other input states/messages are held fixed. -/
theorem edge_width_range {A Z Q : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (V : DualTuple K X)
    (a : A) (i j : I) (send : X j → Z) (hs : Function.Surjective send)
    (decode : Z → Q) (encodeNext : X i → Q) (off : X i)
    (hdec : ∀ x, decode (send x)=encodeNext (M a i j x+off))
    (hf : V i≤fiberDual encodeNext)
    [Fintype Z] [Fintype (LinearMap.range ((rowEvalMap (V i)).comp (M a i j)))] :
    Fintype.card (LinearMap.range ((rowEvalMap (V i)).comp (M a i j)))≤Fintype.card Z := by
  apply range_card_le _ send hs
  intro x y he
  have h : encodeNext (M a i j x+off)=encodeNext (M a i j y+off) := by
    rw [←hdec,←hdec,he]
  have hz := rowEvalMap_fiber (V i) encodeNext hf _ _ h
  rw [map_add,map_add] at hz
  exact add_right_cancel hz

end Nightfall.GSP.Predictive
