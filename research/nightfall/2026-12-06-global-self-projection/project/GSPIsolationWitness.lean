import GSPFiniteWitness

namespace Nightfall.GSP.Isolation
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open scoped BigOperators
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i)

/-- Actual path rows of length at most t; each nontrivial constructor
prepends one block coupling to a shorter path. No linear combinations
are included in this set. -/
def pathSet : ℕ → (i : I) → Set (X i→ₗ[K] K)
  | 0,i => C i
  | t+1,j => pathSet t j ∪
      {f | ∃ (a : A) (i : I) (g : X i→ₗ[K] K),g∈pathSet t i ∧ f=g.comp (M a i j)}

def pathSpan (t : ℕ) (i : I) : Submodule K (X i→ₗ[K] K) :=
  Submodule.span K (pathSet C M t i)

theorem pathSpan_step (t : ℕ) (i : I) :
    pathSpan C M t i≤pathSpan C M (t+1) i := by
  apply Submodule.span_mono
  intro f hf
  exact Or.inl hf

theorem pathSpan_mono (i : I) : Monotone (fun t=>pathSpan C M t i) :=
  monotone_nat_of_le_succ (fun t=>pathSpan_step C M t i)

theorem pathSpan_le (t : ℕ) (i : I) :
    pathSpan C M t i≤leastRows C M i := by
  induction t generalizing i with
  | zero =>
    apply Submodule.span_le.mpr
    exact (leastRows_admissible C M).1 i
  | succ t ih =>
    apply Submodule.span_le.mpr
    intro f hf
    rcases hf with h|⟨a,j,g,hg,rfl⟩
    · exact ih i (Submodule.subset_span h)
    · exact (leastRows_admissible C M).2 a j i g (ih j (Submodule.subset_span hg))

def pullBlock (a : A) (i j : I) : (X i→ₗ[K] K)→ₗ[K] (X j→ₗ[K] K) where
  toFun g := g.comp (M a i j)
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

theorem pathSpan_pull (t : ℕ) (a : A) (i j : I) (g : X i→ₗ[K] K)
    (hg : g∈pathSpan C M t i) : g.comp (M a i j)∈pathSpan C M (t+1) j := by
  have h : pathSpan C M t i ≤ (pathSpan C M (t+1) j).comap (pullBlock M a i j) := by
    apply Submodule.span_le.mpr
    intro f hf
    change f.comp (M a i j)∈pathSpan C M (t+1) j
    exact Submodule.subset_span (Or.inr ⟨a,i,f,hf,rfl⟩)
  exact h hg

theorem pathSpan_fixed (t : ℕ)
    (h : ∀ i,pathSpan C M t i=pathSpan C M (t+1) i) :
    ∀ i,pathSpan C M t i=leastRows C M i := by
  intro i
  apply le_antisymm (pathSpan_le C M t i)
  apply leastRows_le C M (pathSpan C M t) _
  constructor
  · intro j f hf
    apply pathSpan_mono C M j (Nat.zero_le t)
    exact Submodule.subset_span hf
  · intro a j k f hf
    rw [h k]
    exact pathSpan_pull C M t a j k f hf

variable [∀ i,FiniteDimensional K (X i)]

/-- Simultaneous local path closure stabilizes after at most the sum
of microscopic dimensions, including networks with empty record spaces. -/
theorem pathSpan_complete :
    ∀ i,pathSpan C M (∑ j,Module.finrank K (X j)) i=leastRows C M i := by
  classical
  let N := ∑ j,Module.finrank K (X j)
  let W := pathSpan C M
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have hstrict (t : ℕ) (ht : t≤N) : ∃ j,W t j<W (t+1) j := by
    by_contra! hh
    have hfixed : ∀ j,W t j=W (t+1) j := by
      intro j
      by_contra hne
      exact hh j (lt_of_le_of_ne (pathSpan_step C M t j) hne)
    have hf := pathSpan_fixed C M t hfixed i
    apply hi
    apply le_antisymm (pathSpan_le C M N i)
    rw [←hf]
    exact pathSpan_mono C M i ht
  have hrank (t : ℕ) (ht : t≤N+1) : t≤∑ j,Module.finrank K (W t j) := by
    induction t with
    | zero => omega
    | succ t ih =>
      obtain ⟨j,hj⟩ := hstrict t (by omega)
      have hsum : (∑ l,Module.finrank K (W t l)) <
          ∑ l,Module.finrank K (W (t+1) l) := by
        apply Finset.sum_lt_sum
        · intro l _
          exact Submodule.finrank_mono (pathSpan_step C M t l)
        · exact ⟨j,Finset.mem_univ j,Submodule.finrank_lt_finrank_of_lt hj⟩
      have := ih (by omega)
      omega
  have hcap : (∑ j,Module.finrank K (W (N+1) j))≤N := by
    apply Finset.sum_le_sum
    intro j _
    have hc := (W (N+1) j).finrank_le
    rw [show Module.finrank K (X j→ₗ[K] K)=Module.finrank K (X j) from Subspace.dual_finrank_eq] at hc
    exact hc
  have := hrank (N+1) le_rfl
  omega

/-- Isolation is the actual local operation which retains component j
and sets every other component to zero. The sum alphabet admits only
one original mode or one isolation mode per tick. -/
def mode (m : Sum A I) : Plant X→ₗ[K] Plant X :=
  match m with
  | .inl a => globalMode M a
  | .inr j => (injectBlock j).comp (readBlock j)

def word : List (Sum A I) → Plant X→ₗ[K] Plant X
  | [] => LinearMap.id
  | a::w => (word w).comp (mode M a)

theorem isolated_block_eval (a : A) (i j : I) (x : Plant X) :
    (mode M (.inl a) (mode M (.inr j) x)) i=M a i j (x j) := by
  change (∑ l,M a i l (Function.update (0 : Plant X) j (x j) l))=_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l hl hne
    simp [Function.update_of_ne hne]
  · simp

/-- Each actual path row is read by a single finite isolated word.
The path's initial projection and next original mode cost two ticks.
The terminal record costs no extra transition. -/
theorem path_witness (t : ℕ) (j : I) (f : X j→ₗ[K] K)
    (hf : f∈pathSet C M t j) :
    ∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
      ∃ w : List (Sum A I),w.length≤2*t ∧
        f.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w) := by
  induction t generalizing j with
  | zero =>
    exact ⟨j,f,hf,[],by simp,by simp [word]⟩
  | succ t ih =>
    rcases hf with h|⟨a,i,g,hg,rfl⟩
    · obtain ⟨l,v,hv,w,hw,he⟩ := ih j f h
      exact ⟨l,v,hv,w,by omega,he⟩
    · obtain ⟨l,v,hv,w,hw,he⟩ := ih i g hg
      refine ⟨l,v,hv,.inr j::.inl a::w,by simp; omega,?_⟩
      apply LinearMap.ext
      intro x
      change g (M a i j (x j))=
        v (word M w (mode M (.inl a) (mode M (.inr j) x)) l)
      have hh := DFunLike.congr_fun he (mode M (.inl a) (mode M (.inr j) x))
      change g ((mode M (.inl a) (mode M (.inr j) x)) i)=_ at hh
      rw [isolated_block_eval] at hh
      exact hh

/-- The printed 2N tick bound for a full strong local row basis. This
uses finite-dimensionality and actual path rows, not arbitrary linear
combinations treated as executable experiments. -/
theorem strong_basis_isolation [Fintype K] [DecidableEq K] [∀ i,Fintype (X i)]
    (j : I) :
    ∃ b : Module.Basis (Fin (Module.finrank K (leastRows C M j))) K (leastRows C M j),
      ∀ k,∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
        ∃ w : List (Sum A I),w.length≤2*(∑ l,Module.finrank K (X l)) ∧
          (b k).val.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w) := by
  obtain ⟨b,hb⟩ := actual_span_basis (leastRows C M j)
    (pathSet C M (∑ l,Module.finrank K (X l)) j) (pathSpan_complete C M j)
  exact ⟨b,fun k=>path_witness C M _ j (b k).val (hb k)⟩

end
end Nightfall.GSP.Isolation
