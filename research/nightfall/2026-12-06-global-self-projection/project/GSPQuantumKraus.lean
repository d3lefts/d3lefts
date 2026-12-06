import GSPQuantumChannel

namespace Nightfall.GSP.Quantum

open scoped InnerProductSpace BigOperators

section Kraus

variable {H G J : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Finite Kraus representation of a trace-preserving quantum channel.
The completeness equation is expressed as a sesquilinear identity
rather than with an explicit choice of orthonormal coordinates. -/
structure KrausFamily (H G E : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [Fintype E] where
  op : E → H →ₗ[ℂ] G
  complete : ∀ x y, (∑ e, inner ℂ (op e x) (op e y)) = inner ℂ x y

def outputEnsemble {E P : Type} [Fintype E]
    (C : KrausFamily H G E) (v : P → H) : E × P → G :=
  fun p => C.op p.1 (v p.2)

/-- Orthogonal output supports imply orthogonal input supports.
This is the perfect-distinction case of data processing, derived
directly from Kraus completeness, with no trace-norm axiom. -/
theorem kraus_orthogonal_backward {E P Q : Type} [Fintype E]
    (C : KrausFamily H G E) (u : P → H) (v : Q → H)
    (ho : OrthogonalSupports (ensembleSupport (outputEnsemble C u))
      (ensembleSupport (outputEnsemble C v))) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  apply ensemble_orthogonal_of_generators u v
  intro p q
  rw [← C.complete (u p) (v q)]
  apply Finset.sum_eq_zero
  intro e he
  exact ho _ (Submodule.subset_span ⟨(e,p),rfl⟩)
    _ (Submodule.subset_span ⟨(e,q),rfl⟩)

/-- It suffices that the produced vectors belong to two orthogonal
subspaces; no selected decomposition of the outputs is needed. -/
theorem kraus_subspace_backward {E P Q : Type} [Fintype E]
    (C : KrausFamily H G E) (u : P → H) (v : Q → H)
    (S T : Submodule ℂ G) (ho : OrthogonalSupports S T)
    (hu : ∀ e p, C.op e (u p) ∈ S)
    (hv : ∀ e q, C.op e (v q) ∈ T) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  apply kraus_orthogonal_backward C u v
  have hS : ensembleSupport (outputEnsemble C u) ≤ S := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨e,p⟩,rfl⟩
    exact hu e p
  have hT : ensembleSupport (outputEnsemble C v) ≤ T := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨e,q⟩,rfl⟩
    exact hv e q
  intro x hx y hy
  exact ho x (hS hx) y (hT hy)

/-- Completeness is preserved by composition, including sequences of
controlled channels with a fixed classical control word. -/
def composeKraus {E D : Type} [Fintype E] [Fintype D]
    (B : KrausFamily G J D) (A : KrausFamily H G E) :
    KrausFamily H J (E × D) where
  op := fun e => (B.op e.2).comp (A.op e.1)
  complete := by
    intro x y
    rw [Fintype.sum_prod_type]
    simp only [LinearMap.comp_apply, B.complete, A.complete]

/-- A normalized mixed preparation has nonzero support. -/
theorem normalized_ensemble_nonzero {P : Type} [Fintype P]
    (v : P → H) (h : ∑ p, ‖v p‖ ^ 2 = 1) :
    ∃ p, v p ≠ 0 := by
  by_contra! hz
  simp [hz] at h

end Kraus

section Sender

variable {H R J G : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A channel on a product input cannot make distinct outputs perfectly
distinguishable unless the changed sender was already distinguishable.
The unchanged mixed input is arbitrary except for nonzero support. -/
theorem kraus_product_sender {E P Q W : Type} [Fintype E]
    (C : KrausFamily J G E) (T : ProductPreparation H R J)
    (u : P → H) (v : Q → H) (r : W → R)
    (hr : ∃ w, r w ≠ 0)
    (ho : OrthogonalSupports
      (ensembleSupport (outputEnsemble C (productEnsemble T u r)))
      (ensembleSupport (outputEnsemble C (productEnsemble T v r)))) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  have h := kraus_orthogonal_backward C _ _ ho
  obtain ⟨w,hw⟩ := hr
  have hn : inner ℂ (r w) (r w) ≠ 0 := by
    intro h0
    exact hw (inner_self_eq_zero.mp h0)
  apply ensemble_orthogonal_of_generators u v
  intro p q
  have hp : T.tensor (u p) (r w) ∈ ensembleSupport (productEnsemble T u r) :=
    Submodule.subset_span ⟨(p,w),rfl⟩
  have hq : T.tensor (v q) (r w) ∈ ensembleSupport (productEnsemble T v r) :=
    Submodule.subset_span ⟨(q,w),rfl⟩
  have hzero := h _ hp _ hq
  rw [T.inner_tensor] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right hn

/-- Recipient-only support distinction on a joint product output
implies distinction of the joint output. This is the partial-trace
step, proved using the tensor inner product. -/
theorem recipient_orthogonal {P Q W V : Type}
    (T : ProductPreparation H R J)
    (u : P → H) (v : Q → H) (r : W → R) (s : V → R)
    (ho : OrthogonalSupports (ensembleSupport u) (ensembleSupport v)) :
    OrthogonalSupports
      (ensembleSupport (productEnsemble T u r))
      (ensembleSupport (productEnsemble T v s)) := by
  apply ensemble_orthogonal_of_generators
  intro p q
  rw [productEnsemble, productEnsemble, T.inner_tensor]
  rw [ho _ (Submodule.subset_span ⟨p.1,rfl⟩)
    _ (Submodule.subset_span ⟨q.1,rfl⟩), zero_mul]

end Sender

end Nightfall.GSP.Quantum
