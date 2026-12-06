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

set_option maxHeartbeats 2000000 in
/-- The selected experiments give a genuinely uniform independent
coordinate vector, not only a rank count. Every basis element comes
from one actual word row and one designated scalar record. -/
theorem local_basis_experiments (C : DualTuple K X)
    (M : A→(i j : I)→X j→ₗ[K] X i) (i : I) :
    ∃ (b : Module.Basis (Fin (Module.finrank K (localRows C M i))) K (localRows C M i)),
      (∀ j,∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
        ∃ w : List A, (b j).val=restrictMap i ((g.comp (readBlock l)).comp (wordLinear M w))) ∧
      (∃ E : X i→ₗ[K] (Fin (Module.finrank K (localRows C M i))→K), (∀ x j,E x j=(b j).val x) ∧
        Function.Surjective E ∧
        sliceMass E (uniform (X i))=uniform (Fin (Module.finrank K (localRows C M i))→K)) := by
  classical
  let P := localRows C M i
  let T := restrictMap i '' wordRows C M
  let S : Set P := {f | (f : X i→ₗ[K] K)∈T}
  have hT : ∀ x∈T,x∈P := by
    intro x hx
    change x ∈ localRows C M i
    rw [local_word_span C M i]
    exact Submodule.subset_span hx
  have himage : P.subtype '' S=T := by
    ext x
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact hf
    · intro hx
      exact ⟨⟨x,hT x hx⟩,hx,rfl⟩
  have hs : Submodule.span K S=⊤ := by
    apply (Submodule.map_injective_of_injective P.injective_subtype)
    rw [Submodule.map_span,himage,Submodule.map_subtype_top]
    exact (local_word_span C M i).symm
  -- Reindexing is unnecessary; use the finite subtype selected by ofSpan.
  let J := ((linearIndepOn_empty K (id : P→P)).extend (Set.empty_subset S))
  let b : Module.Basis J K P := Module.Basis.ofSpan hs.ge
  letI : Fintype J := Fintype.ofFinite J
  let e : J ≃ Fin (Module.finrank K P) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Module.finrank_eq_card_basis b])
  let b' := b.reindex e
  refine ⟨b',?_,?_⟩
  · intro j
    have hm : b (e.symm j)∈S := Module.Basis.ofSpan_subset hs.ge ⟨e.symm j,rfl⟩
    change (b (e.symm j)).val ∈ T at hm
    obtain ⟨f,hf,he⟩ := hm
    obtain ⟨l,g,hg,w,rfl⟩ := hf
    exact ⟨l,g,hg,w,by simpa [b',Module.Basis.reindex_apply] using he.symm⟩
  · let E : X i →ₗ[K] (Fin (Module.finrank K P) → K) := LinearMap.pi (fun j => (b' j).val)
    have hE : Function.Surjective E := by
      intro v
      let f : P→ₗ[K] K := b'.constr K v
      obtain ⟨x,hx⟩ := rowEvalMap_surjective P f
      refine ⟨x,?_⟩
      funext j
      have hh := DFunLike.congr_fun hx (b' j)
      change (b' j).val x = f (b' j) at hh
      exact hh.trans (b'.constr_basis K v j)
    exact ⟨E,fun _ _=>rfl,hE,uniform_linear_image E hE⟩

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
