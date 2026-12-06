import GSPMinima
import GSPFeedback

namespace Nightfall.GSP.Quantum

open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open scoped InnerProductSpace BigOperators

section Support

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def OrthogonalSupports (S T : Submodule ℂ H) : Prop :=
  ∀ u∈S,∀ v∈T,inner ℂ u v=0

/-- Perfect binary distinction by a dilation. The test consists of
actual linear maps to outcome/environment spaces, preserving inner
products when the two orthogonal outcome sectors are added. -/
structure BinaryTest (H Y N : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup N] [InnerProductSpace ℂ N] where
  yes : H →ₗ[ℂ] Y
  no : H →ₗ[ℂ] N
  preserve : ∀ u v,inner ℂ (yes u) (yes v)+inner ℂ (no u) (no v)=inner ℂ u v

theorem binary_test_separates {Y N : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    (test : BinaryTest H Y N) (S T : Submodule ℂ H)
    (hS : ∀ u∈S,test.no u=0)
    (hT : ∀ v∈T,test.yes v=0) :
    OrthogonalSupports S T := by
  intro u hu v hv
  rw [←test.preserve u v,hS u hu,hT v hv]
  simp

/-- Finite orthogonal nonzero representatives give an actual independent
family, hence the number of labels cannot exceed Hilbert dimension. -/
theorem orthogonal_label_dimension {Z : Type} [Fintype Z]
    [FiniteDimensional ℂ H] (S : Z → Submodule ℂ H)
    (hn : ∀ z,∃ v∈S z,v≠0)
    (ho : ∀ z w,z≠w → OrthogonalSupports (S z) (S w)) :
    Fintype.card Z≤Module.finrank ℂ H := by
  classical
  choose v hv hnz using hn
  have hi : Pairwise (fun z w => inner ℂ (v z) (v w)=0) := by
    intro z w h
    exact ho z w h (v z) (hv z) (v w) (hv w)
  have hlin : LinearIndependent ℂ v :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hnz hi
  exact hlin.fintype_card_le_finrank

end Support

section LinearClosure

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X H : I → Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,NormedAddCommGroup (H i)] [∀ i,InnerProductSpace ℂ (H i)]

/-- The set of classical rows whose unequal values force a perfectly
distinguishable pair of local encoded quantum states. The definition
is not a rank or dimension assumption. -/
def separatingRows (sep : (i : I) → X i → X i → Prop) (i : I) :
    Submodule K (X i →ₗ[K] K) where
  carrier := {f | ∀ x y,f x≠f y → sep i x y}
  zero_mem' := by intro x y h; exact (h rfl).elim
  add_mem' := by
    intro f g hf hg x y h
    by_cases h1 : f x=f y
    · apply hg x y
      intro h2
      apply h
      change f x+g x=f y+g y
      rw [h1,h2]
    · exact hf x y h1
  smul_mem' := by
    intro a f hf x y h
    apply hf x y
    intro he
    apply h
    change a*f x=a*f y
    rw [he]

/-- Exact backward propagation of perfect distinction across every
individual coupling. The premise hback is the physical data-processing
bridge: exact product evolution cannot turn a nondistinguishable
single changed factor into a perfectly distinguishable output factor.
It must be discharged for the actual CPTP density-matrix model. -/
theorem strong_separating_rows {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (sep : (i : I) → X i → X i → Prop)
    (hrec : ∀ i f,f∈C i → ∀ u v,f u≠f v → sep i u v)
    (hback : ∀ a i j u v,
      sep i (M a i j u+offset a i) (M a i j v+offset a i) → sep j u v) :
    ∀ i,leastRows C M i ≤ separatingRows sep i := by
  apply leastRows_le C M
  constructor
  · exact hrec
  · intro a i j f hf u v hn
    apply hback a i j u v
    apply hf
    intro he
    apply hn
    rw [map_add,map_add] at he
    exact add_right_cancel he

/-- Distinct actual row labels require mutually orthogonal supports.
Every label is represented because the row evaluation is surjective. -/
theorem row_support_lower {Y L : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] [Fintype K] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]
    (V : Submodule K (Y →ₗ[K] K))
    (S : Y → Submodule ℂ L) (hn : ∀ x,∃ v∈S x,v≠0)
    (hs : ∀ x y,rowEvalMap V x≠rowEvalMap V y →
      OrthogonalSupports (S x) (S y))
    [Fintype (V →ₗ[K] K)] :
    Fintype.card K ^ Module.finrank K V≤Module.finrank ℂ L := by
  classical
  let r : (V →ₗ[K] K) → Y := fun z => Classical.choose (rowEvalMap_surjective V z)
  have hr : ∀ z,rowEvalMap V (r z)=z := fun z =>
    Classical.choose_spec (rowEvalMap_surjective V z)
  have hc := orthogonal_label_dimension (fun z => S (r z))
    (fun z => hn (r z)) (by
      intro z w hne
      apply hs
      rw [hr,hr]
      exact hne)
  have hd := dual_card (K := K) (Y := V)
  rw [Nat.card_eq_fintype_card] at hd
  rw [hd] at hc
  exact hc

/-- Strong quantum alphabet/dimension converse from the physical
perfect-distinction transfer premises, with the actual least row
space and arbitrary mixed-state support subspaces. This is a proof
component of 6.4, not a certified substitute for the CPTP bridge. -/
theorem strong_quantum_dimension_core {A : Type}
    [Fintype K] [∀ i,FiniteDimensional K (X i)] [∀ i,FiniteDimensional ℂ (H i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (S : (i : I) → X i → Submodule ℂ (H i))
    (hn : ∀ i x,∃ v∈S i x,v≠0)
    (hrec : ∀ i f,f∈C i → ∀ u v,f u≠f v → OrthogonalSupports (S i u) (S i v))
    (hback : ∀ a i j u v,
      OrthogonalSupports (S i (M a i j u+offset a i)) (S i (M a i j v+offset a i)) →
        OrthogonalSupports (S j u) (S j v))
    [∀ i,Fintype (leastRows C M i →ₗ[K] K)] :
    ∀ i,Fintype.card K ^ Module.finrank K (leastRows C M i)≤
      Module.finrank ℂ (H i) := by
  let sep := fun i u v => OrthogonalSupports (S i u) (S i v)
  have hrow := strong_separating_rows C M offset sep hrec hback
  intro i
  apply row_support_lower (leastRows C M i) (S i) (hn i)
  intro x y hne
  have he : ∃ f : leastRows C M i,f.val x≠f.val y := by
    by_contra! h
    apply hne
    ext f
    exact h f
  obtain ⟨f,hf⟩ := he
  exact hrow i f.property x y hf

/-- For record-only quantum realization, a contextual word witnessing
unequal record histories forces distinction of the one altered local
factor. This lemma uses the actual local predictive row labels. The
hphysical premise is exactly the product/CPTP/record-measurement bridge,
which must be proved from the density-matrix semantics. -/
theorem weak_quantum_dimension_core {A : Type}
    [Fintype K] [∀ i,FiniteDimensional K (X i)] [∀ i,FiniteDimensional ℂ (H i)]
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (S : (i : I) → X i → Submodule ℂ (H i))
    (hn : ∀ i x,∃ v∈S i x,v≠0)
    (hphysical : ∀ i u v b w,
      record C (run (networkStep M offset) w (Function.update b i u)) ≠
      record C (run (networkStep M offset) w (Function.update b i v)) →
      OrthogonalSupports (S i u) (S i v))
    [∀ i,Fintype (localRows C M i →ₗ[K] K)] :
    ∀ i,Fintype.card K ^ Module.finrank K (localRows C M i)≤
      Module.finrank ℂ (H i) := by
  classical
  intro i
  apply row_support_lower (localRows C M i) (S i) (hn i)
  intro u v hne
  have h : ¬ ContextEq (TraceEq (networkStep M offset) (record C)) i u v :=
    fun he => hne ((context_iff_local_label C M offset i u v).mp he)
  unfold ContextEq TraceEq at h
  push_neg at h
  obtain ⟨b,w,hbw⟩ := h
  exact hphysical i u v b w hbw

end LinearClosure

end Nightfall.GSP.Quantum
