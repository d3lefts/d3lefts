import GSPPredictive
import GSPMinima

namespace Nightfall.GSP.Predictive
open Nightfall.GSP.Linear
open scoped BigOperators
noncomputable section

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
variable {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i)

def boundedWordRows (t : ℕ) : Set (Plant X→ₗ[K] K) :=
  {f | ∃ (i : I) (g : X i→ₗ[K] K), g∈C i ∧
    ∃ w : List A,w.length≤t ∧ f=(g.comp (readBlock i)).comp (wordLinear M w)}

def boundedPredictRows (t : ℕ) : Submodule K (Plant X→ₗ[K] K) :=
  Submodule.span K (boundedWordRows C M t)

theorem bounded_mono : Monotone (boundedPredictRows C M) := by
  intro a b hab
  apply Submodule.span_mono
  rintro f ⟨i,g,hg,w,hw,rfl⟩
  exact ⟨i,g,hg,w,hw.trans hab,rfl⟩

theorem bounded_le_predict (t : ℕ) :
    boundedPredictRows C M t≤predictRows C M := by
  apply Submodule.span_mono
  rintro f ⟨i,g,hg,w,_,rfl⟩
  exact ⟨i,g,hg,w,rfl⟩

def pullRow (a : A) : (Plant X→ₗ[K] K)→ₗ[K] (Plant X→ₗ[K] K) where
  toFun f := f.comp (globalMode M a)
  map_add' := by intro f g; ext x; rfl
  map_smul' := by intro c f; ext x; rfl

theorem bounded_pull (t : ℕ) (a : A) (f : Plant X→ₗ[K] K)
    (hf : f∈boundedPredictRows C M t) :
    f.comp (globalMode M a)∈boundedPredictRows C M (t+1) := by
  have h : boundedPredictRows C M t ≤
      (boundedPredictRows C M (t+1)).comap (pullRow M a) := by
    apply Submodule.span_le.mpr
    rintro g ⟨i,v,hv,w,hw,rfl⟩
    change ((v.comp (readBlock i)).comp (wordLinear M w)).comp (globalMode M a)∈boundedPredictRows C M (t+1)
    apply Submodule.subset_span
    refine ⟨i,v,hv,a::w,by simpa using Nat.succ_le_succ hw,?_⟩
    rw [wordLinear,←LinearMap.comp_assoc]
  exact h hf

/-- Once a round does not enlarge the span, every later experiment row
is already in it. The argument uses the genuine individual words. -/
theorem bounded_fixed (t : ℕ)
    (h : boundedPredictRows C M t=boundedPredictRows C M (t+1)) :
    boundedPredictRows C M t=predictRows C M := by
  apply le_antisymm (bounded_le_predict C M t)
  apply Submodule.span_le.mpr
  rintro f ⟨i,g,hg,w,rfl⟩
  induction w with
  | nil =>
    exact Submodule.subset_span ⟨i,g,hg,[],by simp,rfl⟩
  | cons a w ih =>
    rw [wordLinear,←LinearMap.comp_assoc]
    rw [h]
    exact bounded_pull C M t a _ ih

variable [FiniteDimensional K (Plant X)]

/-- After at most the microscopic vector-space dimension, the
experiment-word span is the full predictive row space. This is the
precise finite test-horizon statement preceding Theorem 4.4. -/
theorem bounded_predictive_complete :
    boundedPredictRows C M (Module.finrank K (Plant X))=predictRows C M := by
  classical
  let N := Module.finrank K (Plant X)
  let W := boundedPredictRows C M
  by_contra h
  change W N≠predictRows C M at h
  have hstrict (t : ℕ) (ht : t≤N) : W t≠W (t+1) := by
    intro he
    have hf := bounded_fixed C M t he
    apply h
    apply le_antisymm (bounded_le_predict C M N)
    rw [←hf]
    exact bounded_mono C M ht
  have hg : ∀ t, t≤N+1 → t≤Module.finrank K (W t) := by
    intro t
    induction t with
    | zero => intro _; omega
    | succ t ih =>
      intro ht
      have hs := hstrict t (by omega)
      have hlt : Module.finrank K (W t)<Module.finrank K (W (t+1)) := by
        by_contra! hh
        exact hs (Submodule.eq_of_le_of_finrank_le (bounded_mono C M (Nat.le_succ t)) hh)
      have := ih (by omega)
      omega
  have hu : Module.finrank K (W (N+1))≤N := by
    have hh := (W (N+1)).finrank_le
    change Module.finrank K (W (N+1))≤Module.finrank K (Module.Dual K (Plant X)) at hh
    rw [Subspace.dual_finrank_eq] at hh
    exact hh
  have := hg (N+1) le_rfl
  omega

/-- The printed N=sum n_i bound, in coordinates of the actual product
space rather than an artificial ambient dimension parameter. -/
theorem bounded_predictive_sum_complete [∀ i,FiniteDimensional K (X i)] :
    boundedPredictRows C M (∑ i,Module.finrank K (X i))=predictRows C M := by
  rw [←Module.finrank_pi_fintype]
  exact bounded_predictive_complete C M

end
end Nightfall.GSP.Predictive
