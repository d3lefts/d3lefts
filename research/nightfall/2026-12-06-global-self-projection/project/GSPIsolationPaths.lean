import GSPFiniteWitness

namespace Nightfall.GSP.Predictive
open scoped BigOperators
open Nightfall.GSP.Linear
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A→(i j : I)→X j→ₗ[K] X i)

/-- Individual backwards coupling paths with a genuine terminal record
row, as opposed to a formal linear combination of experiments. -/
inductive CouplingPath (C : DualTuple K X)
    (M : A → (i j : I) → X j→ₗ[K] X i) : I → Type
  | obs (i : I) (f : X i→ₗ[K] K) (hf : f∈C i) : CouplingPath C M i
  | edge (a : A) (i j : I) (p : CouplingPath C M i) : CouplingPath C M j

variable {C M} in
def pathRow : {i : I}→ CouplingPath C M i→(X i→ₗ[K] K)
  | _, .obs _ f _ => f
  | _, .edge a i j p => (pathRow p).comp (M a i j)

variable {C M} in
def pathLength : {i : I}→ CouplingPath C M i→ ℕ
  | _, .obs _ _ _ => 0
  | _, .edge _ _ _ p => pathLength p+1

def boundedPaths (t : ℕ) (i : I) : Submodule K (X i→ₗ[K] K) :=
  Submodule.span K {f | ∃ p : CouplingPath C M i,pathLength p≤t ∧ pathRow p=f}

theorem boundedPath_mono (t u : ℕ) (h : t≤u) (i : I) :
    boundedPaths C M t i≤ boundedPaths C M u i := by
  apply Submodule.span_mono
  rintro f ⟨p,hp,rfl⟩
  exact ⟨p,hp.trans h,rfl⟩

theorem path_mem_least {i : I} (p : CouplingPath C M i) :
    pathRow p∈leastRows C M i := by
  induction p with
  | obs i f hf => exact (leastRows_admissible C M).1 i hf
  | edge a i j p ih => exact (leastRows_admissible C M).2 a i j _ ih

theorem boundedPath_le (t : ℕ) (i : I) : boundedPaths C M t i≤ leastRows C M i := by
  apply Submodule.span_le.mpr
  rintro f ⟨p,_,rfl⟩
  exact path_mem_least C M p

def edgePull (a : A) (i j : I) : (X i→ₗ[K] K)→ₗ[K] (X j→ₗ[K] K) where
  toFun f := f.comp (M a i j)
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

theorem path_pull (t : ℕ) (a : A) (i j : I) (f : X i→ₗ[K] K)
    (hf : f∈boundedPaths C M t i) :
    f.comp (M a i j)∈boundedPaths C M (t+1) j := by
  have h : boundedPaths C M t i≤
      (boundedPaths C M (t+1) j).comap (edgePull M a i j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    apply Submodule.subset_span
    exact ⟨CouplingPath.edge a i j p,by simpa [pathLength] using Nat.succ_le_succ hp,rfl⟩
  exact h hf

theorem path_stationary (t : ℕ)
    (h : ∀ i,boundedPaths C M t i=boundedPaths C M (t+1) i) :
    ∀ i,boundedPaths C M t i=leastRows C M i := by
  have ha : Admissible C M (boundedPaths C M t) := by
    constructor
    · intro i f hf
      exact Submodule.subset_span ⟨CouplingPath.obs i f hf,by simp [pathLength],rfl⟩
    · intro a i j f hf
      rw [h j]
      exact path_pull C M t a i j f hf
  intro i
  exact le_antisymm (boundedPath_le C M t i) (leastRows_le C M _ ha i)

variable [∀ i,FiniteDimensional K (X i)]

/-- Each strict round increases the sum of local row-space ranks.
Hence every least local space is spanned by paths of length ≤ N. -/
theorem bounded_paths_complete :
    ∀ i,boundedPaths C M (∑ j,Module.finrank K (X j)) i=leastRows C M i := by
  classical
  let N := ∑ j,Module.finrank K (X j)
  let W := boundedPaths C M
  by_contra! h
  obtain ⟨i,hi⟩ := h
  have hstrict (t : ℕ) (ht : t≤N) : ∃ j,W t j≠W (t+1) j := by
    by_contra! hn
    have hs := path_stationary C M t hn
    apply hi
    apply le_antisymm (boundedPath_le C M N i)
    rw [←hs i]
    exact boundedPath_mono C M t N ht i
  have hinc (t : ℕ) (ht : t≤N) :
      (∑ j,Module.finrank K (W t j))<(∑ j,Module.finrank K (W (t+1) j)) := by
    obtain ⟨j,hj⟩ := hstrict t ht
    apply Finset.sum_lt_sum
    · intro l _
      exact Submodule.finrank_mono (boundedPath_mono C M t (t+1) (Nat.le_succ t) l)
    · refine ⟨j,Finset.mem_univ _,?_⟩
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (boundedPath_mono C M t (t+1) (Nat.le_succ t) j) hj)
  have hr (t : ℕ) (ht : t≤N+1) : t≤∑ j,Module.finrank K (W t j) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have h := hinc t (by omega)
      have h' := ih (by omega)
      omega
  have hc : (∑ j,Module.finrank K (W (N+1) j))≤N := by
    apply Finset.sum_le_sum
    intro j _
    have h := Submodule.finrank_le (W (N+1) j)
    change Module.finrank K (W (N+1) j)≤Module.finrank K (Module.Dual K (X j)) at h
    rw [Subspace.dual_finrank_eq] at h
    exact h
  have hh := hr (N+1) (le_refl _)
  omega

/-- Each isolation mode is the actual projection to one owned block. -/
def isolate (i : I) : Plant X→ₗ[K] Plant X :=
  (injectBlock i).comp (readBlock i)

theorem sum_inject (x : Plant X) : (∑ i,injectBlock (K:=K) i (x i))=x := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [injectBlock]
  · intro i _ hi
    simp [injectBlock,Function.update_of_ne (Ne.symm hi)]
  · simp

def isolatedModes : Sum A I → (i j : I)→X j→ₗ[K] X i
  | .inl a => M a
  | .inr k => fun i j=>(readBlock i).comp ((isolate k).comp (injectBlock j))

theorem isolatedMode_eval (j : I) :
    globalMode (isolatedModes M) (.inr j)=isolate (K:=K) j := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ l,(readBlock (K:=K) i) (isolate (K:=K) j (injectBlock (K:=K) l (x l)))) =
    (readBlock (K:=K) i) (isolate (K:=K) j x)
  rw [←map_sum,←map_sum,sum_inject]

theorem block_mode_restrict (a : A) (i j : I) :
    (readBlock i).comp ((globalMode M a).comp (injectBlock j))=M a i j := by
  ext x
  change (∑ l,M a i l ((Function.update (0 : Plant X) j x) l))=M a i j x
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [Function.update_of_ne hl]
  · simp

variable {C M} in
/-- A path is read by a concrete isolate--update word of length twice
the path length. A zero-length path needs no tick. -/
def pathWord : {i : I}→ CouplingPath C M i→ List (Sum A I)
  | _, .obs _ _ _ => []
  | _, .edge a _ j p => .inr j :: .inl a :: pathWord p

omit [∀ i,FiniteDimensional K (X i)] in
theorem path_word_length {i : I} (p : CouplingPath C M i) :
    (pathWord p).length=2*pathLength p := by
  induction p with
  | obs => rfl
  | edge a i j p ih => simp [pathWord,pathLength,ih]; omega

omit [∀ i,FiniteDimensional K (X i)] in
theorem path_executable {i : I} (p : CouplingPath C M i) :
    ∃ (l : I) (g : X l→ₗ[K] K),g∈C l ∧
      (g.comp (readBlock l)).comp (wordLinear (isolatedModes M) (pathWord p))=
      (pathRow p).comp (readBlock i) := by
  induction p with
  | obs i f hf => exact ⟨i,f,hf,by simp [pathWord,pathRow,wordLinear]⟩
  | edge a i j p ih =>
    obtain ⟨l,g,hg,he⟩ := ih
    refine ⟨l,g,hg,?_⟩
    rw [pathWord,wordLinear,wordLinear,←LinearMap.comp_assoc,←LinearMap.comp_assoc,
      he,isolatedMode_eval]
    change (((pathRow p).comp (readBlock i)).comp
      (globalMode M a)).comp (isolate j) = _
    rw [isolate,pathRow]
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (block_mode_restrict M a i j) (x j)
    exact congrArg (pathRow p) h

end
end Nightfall.GSP.Predictive
