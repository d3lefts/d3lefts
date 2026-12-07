import GSPBasisExperiments

namespace Nightfall.GSP.Predictive
open Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GEv6
open scoped BigOperators
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable {A : Type} (C : DualTuple K X)
variable (M : A→(i j : I)→X j→ₗ[K] X i)

def shortRows (t : ℕ) : Set (Plant X→ₗ[K] K) :=
  {f | ∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
    ∃ w : List A,w.length≤t ∧ f=(g.comp (readBlock i)).comp (wordLinear M w)}

def shortSpace (t : ℕ) : Submodule K (Plant X→ₗ[K] K) :=
  Submodule.span K (shortRows C M t)

def pullRow (a : A) : (Plant X→ₗ[K] K)→ₗ[K] (Plant X→ₗ[K] K) where
  toFun f := f.comp (globalMode M a)
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

theorem short_monotone : Monotone (shortSpace C M) := by
  intro t u h
  apply Submodule.span_mono
  rintro f ⟨i,g,hg,w,hw,rfl⟩
  exact ⟨i,g,hg,w,hw.trans h,rfl⟩

theorem short_le_all (t : ℕ) : shortSpace C M t≤ predictRows C M := by
  apply Submodule.span_mono
  rintro f ⟨i,g,hg,w,_,rfl⟩
  exact ⟨i,g,hg,w,rfl⟩

theorem pull_short (t : ℕ) (a : A) :
    (shortSpace C M t).map (pullRow M a)≤ shortSpace C M (t+1) := by
  rw [shortSpace,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨f,⟨i,g,hg,w,hw,rfl⟩,rfl⟩
  apply Submodule.subset_span
  exact ⟨i,g,hg,a::w,by simp; omega, rfl⟩

theorem short_stable_all (t : ℕ) (ht : shortSpace C M t=shortSpace C M (t+1)) :
    shortSpace C M t=predictRows C M := by
  apply le_antisymm (short_le_all C M t)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,g,hg,w,rfl⟩
  induction w with
  | nil => exact Submodule.subset_span ⟨i,g,hg,[],by simp,rfl⟩
  | cons a w ih =>
    have hm : pullRow M a ((g.comp (readBlock i)).comp (wordLinear M w)) ∈
        (shortSpace C M t).map (pullRow M a) := Submodule.mem_map.mpr ⟨_,ih,rfl⟩
    have h := pull_short C M t a hm
    rw [←ht] at h
    exact h

/-- The finite-height bound is derived from strict rank increments
until the first stationary short-word span. No oracle word length. -/
theorem short_at_dimension [FiniteDimensional K (Plant X)] :
    shortSpace C M (Module.finrank K (Plant X))=predictRows C M := by
  classical
  let N := Module.finrank K (Plant X)
  by_contra h
  have hstrict (t : ℕ) (ht : t≤N) :
      shortSpace C M t < shortSpace C M (t+1) := by
    apply lt_of_le_of_ne (short_monotone C M (Nat.le_succ t))
    intro he
    apply h
    apply le_antisymm (short_le_all C M N)
    rw [←short_stable_all C M t he]
    exact short_monotone C M ht
  have hrank (t : ℕ) (ht : t≤N+1) : t≤Module.finrank K (shortSpace C M t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict t (by omega))
      have hle := ih (by omega)
      omega
  have hN := hrank (N+1) (le_refl _)
  have hcap := Submodule.finrank_le (shortSpace C M (N+1))
  have hdual : Module.finrank K (Plant X→ₗ[K] K)=N := by
    exact Subspace.dual_finrank_eq
  rw [hdual] at hcap
  omega

/-- A basis can be chosen from actual words of length at most the
microscopic dimension, not merely from arbitrary linear combinations. -/
theorem finite_experiment_basis [Fintype K] [DecidableEq K]
    [∀ i,Fintype (X i)] [FiniteDimensional K (Plant X)] :
    ∃ b : Module.Basis (Fin (Module.finrank K (predictRows C M))) K (predictRows C M),
      ∀ j,∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
        ∃ w : List A,w.length≤Module.finrank K (Plant X) ∧
          (b j).val=(g.comp (readBlock i)).comp (wordLinear M w) := by
  exact actual_span_basis (predictRows C M) _ (short_at_dimension C M)

end
end Nightfall.GSP.Predictive
