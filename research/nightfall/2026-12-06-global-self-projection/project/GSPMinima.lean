import GSPPredictive

namespace Nightfall.GSP.Predictive

open Nightfall.GSP.Linear
open scoped BigOperators

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

/-- The total input decomposes as the sum of its local block embeddings. -/
theorem sum_injectBlock (x : Plant X) :
    (∑ i,injectBlock (K := K) i (x i))=x := by
  classical
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [injectBlock]
  · intro i hi hne
    simp [injectBlock,Function.update_of_ne (Ne.symm hne)]
  · simp

theorem restrict_global_mode {A : Type}
    (M : A → (i j : I) → X j →ₗ[K] X i) (a : A)
    (f : Plant X →ₗ[K] K) (j : I) :
    restrictMap j (f.comp (globalMode M a)) =
      ∑ i,(restrictMap i f).comp (M a i j) := by
  classical
  ext x
  change f (globalMode M a (injectBlock (K := K) j x)) = _
  rw [←sum_injectBlock (K := K) (globalMode M a (injectBlock (K := K) j x)),map_sum]
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have he : globalMode M a (injectBlock (K := K) j x) i=M a i j x := by
    change (∑ l,M a i l (injectBlock (K := K) j x l))=_
    rw [Finset.sum_eq_single j]
    · simp [injectBlock]
    · intro l hl hne
      simp [injectBlock,Function.update_of_ne hne]
    · simp
  rw [he]
  rfl

/-- Every complete word row, when restricted to a block, lies in the
least original strong row closure. This is the actual no-overhead-
reversal inequality P_i ⊆ V_i, allowing cancellation in full words. -/
theorem localRows_le_strong {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) (j : I) :
    localRows C M j≤leastRows C M j := by
  classical
  let V := leastRows C M
  have hV := leastRows_admissible C M
  let P : Submodule K (Plant X →ₗ[K] K) :=
    ⨅ i, (V i).comap (restrictMap i)
  have hrecord : ∀ i f, f∈C i → f.comp (readBlock i)∈P := by
    intro i f hf
    change _ ∈ ⨅ i,(V i).comap (restrictMap i)
    rw [Submodule.mem_iInf]
    intro j
    change restrictMap j (f.comp (readBlock i))∈V j
    by_cases hj : j=i
    · subst j
      have he : restrictMap i (f.comp (readBlock i))=f := by
        ext x
        change f (injectBlock (K := K) i x i)=f x
        simp [injectBlock]
      rw [he]
      exact hV.1 i hf
    · have he : restrictMap j (f.comp (readBlock i))=0 := by
        ext x
        change f (injectBlock (K := K) j x i)=0
        simp [injectBlock,Function.update_of_ne (Ne.symm hj)]
      rw [he]
      exact (V j).zero_mem
  have hpull : ∀ a f, f∈P → f.comp (globalMode M a)∈P := by
    intro a f hf
    change f∈ ⨅ i,(V i).comap (restrictMap i) at hf
    rw [Submodule.mem_iInf] at hf
    change _∈ ⨅ i,(V i).comap (restrictMap i)
    rw [Submodule.mem_iInf]
    intro j
    change restrictMap j (f.comp (globalMode M a))∈V j
    rw [restrict_global_mode]
    exact (V j).sum_mem (fun i hi => hV.2 a i j _ (hf i))
  have hword : ∀ (w : List A) i f, f∈C i →
      (f.comp (readBlock i)).comp (wordLinear M w)∈P := by
    intro w
    induction w with
    | nil =>
      intro i f hf
      simpa [wordLinear] using hrecord i f hf
    | cons a w ih =>
      intro i f hf
      rw [wordLinear,← LinearMap.comp_assoc]
      exact hpull a _ (ih i f hf)
  have hW : predictRows C M≤P := by
    apply Submodule.span_le.mpr
    rintro f ⟨i,g,hg,w,rfl⟩
    exact hword w i g hg
  intro g hg
  obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hg
  have h := hW hf
  change f∈ ⨅ i,(V i).comap (restrictMap i) at h
  rw [Submodule.mem_iInf] at h
  exact h j

theorem central_label_from_local {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (x y : Plant X)
    (h : ∀ i,rowEvalMap (localRows C M i) (x i)=rowEvalMap (localRows C M i) (y i)) :
    rowEvalMap (predictRows C M) x=rowEvalMap (predictRows C M) y := by
  apply (trace_iff_central_label C M offset x y).mp
  apply context_product I X _ (trace_equivalence _ _)
  intro i
  exact (context_iff_local_label C M offset i _ _).mpr (h i)

theorem local_label_single_move {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (x y : Plant X)
    (h : rowEvalMap (predictRows C M) x=rowEvalMap (predictRows C M) y)
    (i : I) (hoff : ∀ j,j≠i → x j=y j) :
    ∀ j,rowEvalMap (localRows C M j) (x j)=rowEvalMap (localRows C M j) (y j) := by
  have he : x-y=injectBlock (K := K) i (x i-y i) := by
    funext j
    by_cases hj : j=i
    · subst j; simp [injectBlock]
    · simp [injectBlock,Function.update_of_ne hj,hoff j hj]
  have hz := (rowEval_eq_iff (predictRows C M) x y).mp h
  intro j
  by_cases hj : j=i
  · subst j
    apply (rowEval_eq_iff (localRows C M i) _ _).mpr
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hf
    rw [he] at hz
    exact hz g hg
  · rw [hoff j hj]

/-- Generic cardinality of a finite-dimensional space's dual. No
particular basis is supplied in the theorem hypotheses. -/
theorem dual_card {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] [Fintype K] :
    Nat.card (Y →ₗ[K] K)=Fintype.card K ^ Module.finrank K Y := by
  classical
  let b := Module.finBasis K Y
  let e := b.dualBasis.equivFun
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

theorem evaluation_alphabet_minimum {Y Z : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] [Fintype K] [Fintype Z]
    (V : Submodule K (Y →ₗ[K] K)) (e : Y → Z) (hs : Function.Surjective e)
    (hf : ∀ x y,e x=e y → rowEvalMap V x=rowEvalMap V y) :
    Fintype.card K ^ Module.finrank K V≤Fintype.card Z := by
  classical
  let r : Z → Y := fun z => Classical.choose (hs z)
  have hr : ∀ z,e (r z)=z := fun z => Classical.choose_spec (hs z)
  have ht : Function.Surjective (fun z => rowEvalMap V (r z)) := by
    intro w
    obtain ⟨x,rfl⟩ := rowEvalMap_surjective V w
    exact ⟨e x,hf _ _ (hr _)⟩
  have hc := Nat.card_le_card_of_surjective _ ht
  rw [dual_card (K := K) (Y := ↥V),Nat.card_eq_fintype_card] at hc
  exact hc

/-- Per-node exact weak alphabet minimum, against arbitrary encoders
and centralized continuation. Attainment is supplied by
weak_linear_realization and the surjectivity of rowEvalMap. -/
theorem weak_alphabet_minimum {A : Type} {Z : I → Type}
    [Fintype K] [∀ i,FiniteDimensional K (X i)] [∀ i,Fintype (Z i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : (i : I) → X i → Z i)
    (hs : ∀ i,Function.Surjective (e i))
    (predict : Plant Z → List A → ((i : I) → (C i →ₗ[K] K)))
    (h : ∀ x w,predict (fun i => e i (x i)) w =
      record C (run (networkStep M offset) w x)) (i : I) :
    Fintype.card K ^ Module.finrank K (localRows C M i)≤Fintype.card (Z i) :=
  evaluation_alphabet_minimum (localRows C M i) (e i) (hs i)
    (predictive_encoder_factors C M offset e predict h i)

theorem central_alphabet_minimum {A Z : Type}
    [Fintype K] [FiniteDimensional K (Plant X)] [Fintype Z]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) (e : Plant X → Z) (hs : Function.Surjective e)
    (predict : Z → List A → ((i : I) → (C i →ₗ[K] K)))
    (h : ∀ x w,predict (e x) w=record C (run (networkStep M offset) w x)) :
    Fintype.card K ^ Module.finrank K (predictRows C M)≤Fintype.card Z := by
  apply evaluation_alphabet_minimum (predictRows C M) e hs
  intro x y he
  apply (trace_iff_central_label C M offset _ _).mp
  intro w
  rw [←h,←h,he]

/-- Centralized realization explicitly uses only the central label at
every tick. Its update is independent of the choice of representative,
because the central trace relation is transition invariant. -/
theorem central_attainment {A : Type}
    [FiniteDimensional K (Plant X)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X) :
    ∃ next : A → (predictRows C M →ₗ[K] K) → (predictRows C M →ₗ[K] K),
    ∃ out : (predictRows C M →ₗ[K] K) → ((i : I) → (C i →ₗ[K] K)),
      (∀ a x,next a (rowEvalMap (predictRows C M) x)=
        rowEvalMap (predictRows C M) (networkStep M offset a x)) ∧
      (∀ x,out (rowEvalMap (predictRows C M) x)=record C x) := by
  classical
  let W := predictRows C M
  let r : (W →ₗ[K] K) → Plant X := fun z => Classical.choose (rowEvalMap_surjective W z)
  have hr : ∀ z,rowEvalMap W (r z)=z :=
    fun z => Classical.choose_spec (rowEvalMap_surjective W z)
  refine ⟨fun a z => rowEvalMap W (networkStep M offset a (r z)),
    fun z => record C (r z),?_,?_⟩
  · intro a x
    have h := (trace_iff_central_label C M offset (r (rowEvalMap W x)) x).mpr (hr _)
    exact (trace_iff_central_label C M offset _ _).mp (trace_after h a)
  · intro x
    have h := (trace_iff_central_label C M offset (r (rowEvalMap W x)) x).mpr (hr _)
    exact h []

/-- All three alphabet minima at once. Exact cardinality is expressed
without rounding, and the proof constructs the encoders and updates
in the preceding theorems. -/
theorem three_tier_cardinalities {A : Type}
    [Fintype K] [FiniteDimensional K (Plant X)] [∀ i,FiniteDimensional K (X i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i) :
    Nat.card (predictRows C M →ₗ[K] K)=
      Fintype.card K ^ Module.finrank K (predictRows C M) ∧
    (∀ i,Nat.card (localRows C M i →ₗ[K] K)=
      Fintype.card K ^ Module.finrank K (localRows C M i)) ∧
    (∀ i,Nat.card (leastRows C M i →ₗ[K] K)=
      Fintype.card K ^ Module.finrank K (leastRows C M i)) ∧
    (∀ i,Module.finrank K (localRows C M i)≤Module.finrank K (leastRows C M i)) := by
  refine ⟨dual_card (K := K) (Y := ↥(predictRows C M)), ?_, ?_, ?_⟩
  · intro i
    exact dual_card (K := K) (Y := ↥(localRows C M i))
  · intro i
    exact dual_card (K := K) (Y := ↥(leastRows C M i))
  · intro i
    exact Submodule.finrank_mono (localRows_le_strong C M i)

end Nightfall.GSP.Predictive
