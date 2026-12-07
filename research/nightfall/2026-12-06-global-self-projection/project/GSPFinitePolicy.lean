import GSPActivationProbability

namespace Nightfall.GSP.Activation
open scoped BigOperators
noncomputable section

/-- All record histories of length at most the chosen finite horizon
have a finite encoding. No limitation on the original seed space. -/
abbrev BoundedHistory (τ : ℕ) := Σ n : Fin (τ+1), Fin n.val→F

instance (τ : ℕ) : Fintype (BoundedHistory τ) := inferInstance

instance : Fintype Action :=
  Fintype.ofEquiv (F×F×F)
    {toFun := fun p=>⟨p.1,p.2.1,p.2.2⟩
     invFun := fun a=>(a.w,a.u,a.g)
     left_inv := by rintro ⟨w,u,g⟩; rfl
     right_inv := by rintro ⟨w,u,g⟩; rfl}

abbrev PolicyTable (τ : ℕ) := BoundedHistory τ→Action

def restrictPolicy (τ : ℕ) (π : List F→Action) : PolicyTable τ :=
  fun h=>π (List.ofFn h.2)

def expandPolicy (τ : ℕ) (table : PolicyTable τ) (h : List F) : Action :=
  if hh : h.length≤τ then table ⟨⟨h.length,by omega⟩,fun i=>h.get i⟩
  else ⟨0,0,0⟩

theorem expand_restrict (τ : ℕ) (π : List F→Action) (h : List F)
    (hh : h.length≤τ) : expandPolicy τ (restrictPolicy τ π) h=π h := by
  simp [expandPolicy,hh,restrictPolicy,List.ofFn_get]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem policy_table_traj (σ : I ≃ I) (head : I)
    (τ : ℕ) (π : List F→Action) (s : State I) (t : ℕ) (ht : t≤τ) :
    policyTraj σ head (expandPolicy τ (restrictPolicy τ π)) s t =
      policyTraj σ head π s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (by omega)
    simp only [policyTraj,he]
    rw [expand_restrict τ π _ (by rw [policy_history_length]; omega)]

theorem policy_table_history (σ : I ≃ I) (head : I)
    (τ : ℕ) (π : List F→Action) (s : State I) :
    history σ head (expandPolicy τ (restrictPolicy τ π)) τ s =
      history σ head π τ s := by
  funext t
  unfold history
  rw [policy_table_traj σ head τ π s t.val (by have := t.isLt; omega)]

theorem policy_table_actions (σ : I ≃ I) (head : I)
    (τ : ℕ) (π : List F→Action) (s : State I) (t : ℕ) (ht : t<τ) :
    recordedAction σ head (expandPolicy τ (restrictPolicy τ π)) s t =
      recordedAction σ head π s t := by
  unfold recordedAction
  rw [policy_table_traj σ head τ π s t (Nat.le_of_lt ht)]
  exact expand_restrict τ π _ (by rw [policy_history_length]; omega)

/-- Pointwise factorization for an arbitrary seed type, including an
infinite seed. The same finite table preserves every input's records
and all charged actions, before any averaging over the seed law. -/
theorem arbitrary_seed_finite_table {R : Type}
    (σ : I ≃ I) (head : I) (τ : ℕ) (π : R→List F→Action) :
    ∃ T : R→PolicyTable τ,
      (∀ r s, history σ head (expandPolicy τ (T r)) τ s =
        history σ head (π r) τ s) ∧
      (∀ r s t,t<τ→ recordedAction σ head (expandPolicy τ (T r)) s t =
        recordedAction σ head (π r) s t) := by
  exact ⟨fun r=>restrictPolicy τ (π r),
    fun r s=>policy_table_history σ head τ (π r) s,
    fun r s t ht=>policy_table_actions σ head τ (π r) s t ht⟩

end
end Nightfall.GSP.Activation
