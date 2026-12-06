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


section DensityEquality

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Quadratic form of the density operator sum |v_p><v_p|.
Equality at every vector is an intrinsic density-operator equality
test over complex Hilbert space, by polarization. -/
noncomputable def densityQuadratic {P : Type} [Fintype P]
    (v : P → G) (z : G) : ℝ :=
  ∑ p, ‖inner ℂ (v p) z‖ ^ 2

def SameDensity {P Q : Type} [Fintype P] [Fintype Q]
    (v : P → G) (w : Q → G) : Prop :=
  ∀ z, densityQuadratic v z = densityQuadratic w z

theorem density_zero_pair {P : Type} [Fintype P]
    (v : P → G) (z : G) (h : densityQuadratic v z = 0) :
    ∀ p, inner ℂ (v p) z = 0 := by
  classical
  intro p
  have hp : ‖inner ℂ (v p) z‖ ^ 2 ≤ densityQuadratic v z := by
    unfold densityQuadratic
    exact Finset.single_le_sum (fun q _ => sq_nonneg ‖inner ℂ (v q) z‖)
      (Finset.mem_univ p)
  rw [h] at hp
  have hz : ‖inner ℂ (v p) z‖ = 0 := by
    nlinarith [norm_nonneg (inner ℂ (v p) z)]
  exact norm_eq_zero.mp hz

/-- Density equality transports support orthogonality even when the
channel output uses an entirely different ensemble decomposition. -/
theorem density_transfer_orthogonal {P Q U V : Type}
    [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
    (p : P → G) (q : Q → G) (u : U → G) (v : V → G)
    (hp : SameDensity p u) (hq : SameDensity q v)
    (h : OrthogonalSupports (ensembleSupport u) (ensembleSupport v)) :
    OrthogonalSupports (ensembleSupport p) (ensembleSupport q) := by
  have hpu : ∀ a b, inner ℂ (p a) (v b) = 0 := by
    intro a b
    apply density_zero_pair p (v b) _ a
    rw [hp (v b)]
    unfold densityQuadratic
    apply Finset.sum_eq_zero
    intro c hc
    rw [h _ (Submodule.subset_span ⟨c,rfl⟩)
      _ (Submodule.subset_span ⟨b,rfl⟩)]
    simp
  apply ensemble_orthogonal_of_generators
  intro a b
  have he : densityQuadratic q (p a) = 0 := by
    rw [hq (p a)]
    unfold densityQuadratic
    apply Finset.sum_eq_zero
    intro c hc
    have hh : inner ℂ (v c) (p a) = 0 := by
      rw [← inner_conj_symm]
      simp [hpu a c]
    rw [hh]
    simp
  have hh := density_zero_pair q (p a) he b
  rw [← inner_conj_symm]
  simp [hh]

end DensityEquality

section ExactEvolution

variable {H R J G O D : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup O] [InnerProductSpace ℂ O]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- The strong encoded-evolution bridge: the actual output density
operators equal the prescribed product encodings. Only the recipient
supports need be orthogonal. This discharges backward propagation
using the physical Kraus completeness and density equality conditions. -/
theorem exact_product_evolution_backward {E P Q W A B C F : Type}
    [Fintype E] [Fintype P] [Fintype Q] [Fintype W]
    [Fintype A] [Fintype B] [Fintype C] [Fintype F]
    (K : KrausFamily J G E)
    (Tin : ProductPreparation H R J)
    (Tout : ProductPreparation O D G)
    (u : P → H) (v : Q → H) (r : W → R)
    (a : A → O) (b : B → O) (c : C → D) (d : F → D)
    (hr : ∃ w, r w ≠ 0)
    (hu : SameDensity (outputEnsemble K (productEnsemble Tin u r))
      (productEnsemble Tout a c))
    (hv : SameDensity (outputEnsemble K (productEnsemble Tin v r))
      (productEnsemble Tout b d))
    (ho : OrthogonalSupports (ensembleSupport a) (ensembleSupport b)) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  apply kraus_product_sender K Tin u v r hr
  exact density_transfer_orthogonal _ _ _ _ hu hv
    (recipient_orthogonal Tout a b c d ho)

/-- A record register with distinct orthogonal basis supports also
gives the weak controlled-record bridge, by the same channel theorem. -/
theorem exact_record_backward {E P Q W A B : Type}
    [Fintype E] [Fintype P] [Fintype Q] [Fintype W]
    [Fintype A] [Fintype B]
    (K : KrausFamily J G E) (Tin : ProductPreparation H R J)
    (u : P → H) (v : Q → H) (r : W → R)
    (a : A → G) (b : B → G)
    (hr : ∃ w, r w ≠ 0)
    (hu : SameDensity (outputEnsemble K (productEnsemble Tin u r)) a)
    (hv : SameDensity (outputEnsemble K (productEnsemble Tin v r)) b)
    (ho : OrthogonalSupports (ensembleSupport a) (ensembleSupport b)) :
    OrthogonalSupports (ensembleSupport u) (ensembleSupport v) := by
  apply kraus_product_sender K Tin u v r hr
  exact density_transfer_orthogonal _ _ _ _ hu hv ho

end ExactEvolution

end Nightfall.GSP.Quantum
