import GSPActualAccess
import GSPPredictive

namespace Nightfall.GSP.Predictive
open scoped BigOperators
open Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GEv6

noncomputable section

variable {K I : Type} [Field K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
  [∀ i,Fintype (X i)]
variable {A : Type}

/-- The actual local rows span the restriction of the full predictive
space. This is the set of experiments that can be selected after encoding. -/
theorem local_word_span (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I) :
    localRows C M i=Submodule.span K (restrictMap i '' wordRows C M) := by
  rw [localRows,predictRows,Submodule.map_span]

section GeneralBasis
variable {L V : Type} [Field L] [Fintype L] [DecidableEq L]
  [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Fintype V]

/-- Hide the choice construction behind an existential, avoiding
normalization of the maximal independent set during basis reindexing. -/
private theorem span_basis_exists (P : Submodule L (V →ₗ[L] L))
    (S : Set P) (hs : Submodule.span L S = ⊤) :
    ∃ (J : Type) (b : Module.Basis J L P), ∀ j,b j∈S := by
  let b := Module.Basis.ofSpan (K := L) (V := ↥P) (s := S) hs.ge
  refine ⟨_,b,?_⟩
  intro j
  exact Module.Basis.ofSpan_subset (K := L) (V := ↥P) (s := S) hs.ge ⟨j,rfl⟩

set_option maxHeartbeats 3000000 in
/-- A spanning set of actual experiments contains a basis. Isolate the
generic linear-algebra instance search from the dependent plant. -/
theorem actual_span_basis (P : Submodule L (V →ₗ[L] L))
    (T : Set (V →ₗ[L] L)) (hT : Submodule.span L T=P) :
    ∃ b : Module.Basis (Fin (Module.finrank L P)) L P,
      ∀ j,(b j).val∈T := by
  classical
  let S : Set P := {f | f.val∈T}
  have hm : ∀ f∈T,f∈P := by
    intro f hf
    rw [←hT]
    exact Submodule.subset_span hf
  have himage : P.subtype '' S=T := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f,hm f hf⟩,hf,rfl⟩
  have hs : Submodule.span L S=⊤ := by
    apply (Submodule.map_injective_of_injective P.injective_subtype)
    rw [Submodule.map_span,himage,Submodule.map_subtype_top,hT]
  obtain ⟨J,b,hb⟩ := span_basis_exists P S hs
  letI : Finite J := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 L P)
  letI : Fintype J := Fintype.ofFinite J
  let e : J ≃ Fin (Module.finrank L P) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Module.finrank_eq_card_basis b])
  refine ⟨b.reindex e,?_⟩
  intro j
  simpa [Module.Basis.reindex_apply,S] using hb (e.symm j)

theorem basis_uniform_eval (P : Submodule L (V →ₗ[L] L))
    (b : Module.Basis (Fin (Module.finrank L P)) L P) :
    ∃ E : V →ₗ[L] (Fin (Module.finrank L P)→L),
      (∀ x j,E x j=(b j).val x) ∧ Function.Surjective E ∧
      sliceMass E (uniform V)=uniform (Fin (Module.finrank L P)→L) := by
  classical
  let E : V →ₗ[L] (Fin (Module.finrank L P)→L) := LinearMap.pi (fun j=>(b j).val)
  have hE : Function.Surjective E := by
    intro v
    let f : P→ₗ[L] L := b.constr L v
    obtain ⟨x,hx⟩ := rowEvalMap_surjective P f
    refine ⟨x,?_⟩
    funext j
    have hh := DFunLike.congr_fun hx (b j)
    change (b j).val x=f (b j) at hh
    exact hh.trans (b.constr_basis L v j)
  exact ⟨E,fun _ _=>rfl,hE,uniform_linear_image E hE⟩

end GeneralBasis

/-- Each local basis consists of actual word experiments and gives
a uniform independent coordinate vector. -/
theorem local_basis_experiments (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I) :
    ∃ (b : Module.Basis (Fin (Module.finrank K (localRows C M i))) K (localRows C M i)),
      (∀ j,∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
        ∃ w : List A, (b j).val=restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w))) ∧
      (∃ E : X i→ₗ[K] (Fin (Module.finrank K (localRows C M i))→K), (∀ x j,E x j=(b j).val x) ∧
        Function.Surjective E ∧
        sliceMass E (uniform (X i))=uniform (Fin (Module.finrank K (localRows C M i))→K)) := by
  classical
  obtain ⟨b,hb⟩ := actual_span_basis (localRows C M i) _ (local_word_span C M i).symm
  refine ⟨b,?_,basis_uniform_eval _ b⟩
  intro j
  obtain ⟨f,hf,he⟩ := hb j
  obtain ⟨l,g,hg,w,rfl⟩ := hf
  exact ⟨l,g,hg,w,he.symm⟩

/-- The tests for a local bound can be selected from the same designated
central basis, not merely from the set of all executable words. -/
theorem local_basis_from_global (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I)
    (b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M)) :
    ∃ (E : X i→ₗ[K] (Fin (Module.finrank K (localRows C M i))→K))
      (pick : Fin (Module.finrank K (localRows C M i)) →
        Fin (Module.finrank K (predictRows C M))),
      (∀ x j,E x j=restrictMap i (b (pick j)).val x) ∧
      sliceMass E (uniform (X i))=uniform (Fin (Module.finrank K (localRows C M i))→K) := by
  classical
  let P := predictRows C M
  have hb : Submodule.span K (Set.range (fun j => (b j).val))=P := by
    have h := congrArg (Submodule.map P.subtype) b.span_eq
    rw [Submodule.map_span,Submodule.map_subtype_top] at h
    rw [←h]
    congr 1
    ext f
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨b j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  have hspan : Submodule.span K
      (restrictMap i '' Set.range (fun j => (b j).val))=localRows C M i := by
    rw [←Submodule.map_span,hb,localRows]
  obtain ⟨c,hc⟩ := actual_span_basis (localRows C M i) _ hspan
  obtain ⟨E,hE,_,hU⟩ := basis_uniform_eval _ c
  have hex (j : Fin (Module.finrank K (localRows C M i))) :
      ∃ k,(c j).val=restrictMap i (b k).val := by
    obtain ⟨_,⟨k,rfl⟩,h⟩ := hc j
    exact ⟨k,h.symm⟩
  choose pick hpick using hex
  exact ⟨E,pick,fun x j=>by rw [hE,hpick],hU⟩

/-- The central basis also consists of individually executable tests. -/
theorem central_basis_experiments (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) :
    ∃ b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M),
      (∀ j,∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
        ∃ w : List A,(b j).val=(g.comp (readBlock l)).comp (wordLinear M w)) ∧
      (∃ E : Plant X→ₗ[K] (Fin (Module.finrank K (predictRows C M))→K),
        (∀ x j,E x j=(b j).val x) ∧ Function.Surjective E ∧
        sliceMass E (uniform (Plant X))=uniform (Fin (Module.finrank K (predictRows C M))→K)) := by
  classical
  obtain ⟨b,hb⟩ := actual_span_basis (predictRows C M) (wordRows C M) rfl
  exact ⟨b,hb,basis_uniform_eval _ b⟩

/-- Actual chosen word output separates into the local restricted row
and the known contribution of all other registers, including affine
offsets. This is the exact subtraction operation used in 4.4. -/
theorem local_experiment_offset (M : A→(i j : I)→X j→ₗ[K] X i)
    (off : A→Plant X) (i l : I) (g : X l→ₗ[K] K)
    (w : List A) (x : Plant X) :
    g (run (networkStep M off) w x l) =
      restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w)) (x i) +
        g (run (networkStep M off) w (Function.update x i 0) l) := by
  have hd : x-Function.update x i 0=injectBlock (K:=K) i (x i) := by
    have h := update_difference (K:=K) x i (x i) 0
    simpa using h
  have hw := word_difference M off w x (Function.update x i 0)
  rw [hd] at hw
  have hg := congrArg (fun z : Plant X=>g (z l)) hw
  change g (run (networkStep M off) w x l-run (networkStep M off) w (Function.update x i 0) l) =
    restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w)) (x i) at hg
  rw [map_sub] at hg
  exact sub_eq_iff_eq_add.mp hg

end
end Nightfall.GSP.Predictive
