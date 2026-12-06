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


section DimensionBridge

open Nightfall.GSP.Linear Nightfall.GSP.Predictive

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X H R J P W E : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
  [∀ i, FiniteDimensional K (X i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, FiniteDimensional ℂ (H i)]
  [∀ i, NormedAddCommGroup (R i)] [∀ i, InnerProductSpace ℂ (R i)]
  [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℂ (J i)]
  [∀ i, Fintype (P i)] [∀ i, Fintype (W i)] [∀ i, Fintype (E i)]

/-- A classical record is a pure basis output in a two-dimensional
complex Hilbert space; use two fixed orthogonal unit vectors. -/
abbrev RecordSpace := EuclideanSpace ℂ (Fin 2)

noncomputable def recordVector (b : Bool) : RecordSpace :=
  EuclideanSpace.single (if b then 1 else 0) 1

theorem recordVector_orthogonal :
    OrthogonalSupports
      (ensembleSupport (fun _ : Unit => recordVector false))
      (ensembleSupport (fun _ : Unit => recordVector true)) := by
  apply ensemble_orthogonal_of_generators
  intro p q
  simp [recordVector, EuclideanSpace.inner_single_left]

/-- The channel to the classical binary record is a finite
trace-preserving Kraus family, evaluated on the two complete
product preparations. No input orthogonality is part of this premise. -/
def KrausRecordWitness
    (T : ∀ i, ProductPreparation (H i) (R i) (J i))
    (v : ∀ i, X i → P i → H i) (i : I) (u w : X i) : Prop :=
  ∃ (r : W i → R i) (C : KrausFamily (J i) RecordSpace (E i)),
    (∑ p, ‖r p‖ ^ 2 = 1) ∧
    SameDensity (outputEnsemble C (productEnsemble (T i) (v i u) r))
      (fun _ : Unit => recordVector false) ∧
    SameDensity (outputEnsemble C (productEnsemble (T i) (v i w) r))
      (fun _ : Unit => recordVector true)

theorem krausRecordWitness_orthogonal
    (T : ∀ i, ProductPreparation (H i) (R i) (J i))
    (v : ∀ i, X i → P i → H i) (i : I) (u w : X i)
    (h : KrausRecordWitness (W := W) (E := E) T v i u w) :
    OrthogonalSupports (ensembleSupport (v i u)) (ensembleSupport (v i w)) := by
  obtain ⟨r,C,hr,hu,hw⟩ := h
  exact exact_record_backward C (T i) _ _ r _ _
    (normalized_ensemble_nonzero r hr) hu hw recordVector_orthogonal

/-- Quantum record-only lower bound in finite Kraus semantics.
The same channel for the two fixed-context inputs is required. -/
theorem weak_quantum_kraus_dimension {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (T : ∀ i, ProductPreparation (H i) (R i) (J i))
    (v : ∀ i, X i → P i → H i)
    (hn : ∀ i x, ∑ p, ‖v i x p‖ ^ 2 = 1)
    (hword : ∀ i u w b acts,
      record C (run (networkStep M offset) acts (Function.update b i u)) ≠
      record C (run (networkStep M offset) acts (Function.update b i w)) →
      KrausRecordWitness (W := W) (E := E) T v i u w)
    [∀ i, Fintype (localRows C M i →ₗ[K] K)] :
    ∀ i, Fintype.card K ^ Module.finrank K (localRows C M i) ≤
      Module.finrank ℂ (H i) := by
  apply weak_quantum_dimension_core C M offset
    (fun i x => ensembleSupport (v i x))
  · intro i x
    obtain ⟨p,hp⟩ := normalized_ensemble_nonzero (v i x) (hn i x)
    exact ⟨v i x p, Submodule.subset_span ⟨p,rfl⟩,hp⟩
  · intro i u w b acts h
    exact krausRecordWitness_orthogonal T v i u w (hword i u w b acts h)

/-- Strong evolution uses a channel to the actual recipient and its
complement. The output density equals the prescribed product density
for each of the two full input preparations. -/
def KrausEvolutionWitness
    (T : ∀ i, ProductPreparation (H i) (R i) (J i))
    (v : ∀ i, X i → P i → H i)
    (i j : I) (u w : X j) (a b : X i) : Prop :=
  ∃ (r : W j → R j) (s t : W i → R i)
    (C : KrausFamily (J j) (J i) (E j)),
    (∑ p, ‖r p‖ ^ 2 = 1) ∧
    SameDensity (outputEnsemble C (productEnsemble (T j) (v j u) r))
      (productEnsemble (T i) (v i a) s) ∧
    SameDensity (outputEnsemble C (productEnsemble (T j) (v j w) r))
      (productEnsemble (T i) (v i b) t)

/-- Quantum strong-memory lower bound in finite Kraus semantics.
Exact state evolution and exact records are the two operational
premises; the pullback of orthogonality is a derived theorem. -/
theorem strong_quantum_kraus_dimension {A : Type}
    (C : DualTuple K X) (M : A → (i j : I) → X j →ₗ[K] X i)
    (offset : A → Plant X)
    (T : ∀ i, ProductPreparation (H i) (R i) (J i))
    (v : ∀ i, X i → P i → H i)
    (hn : ∀ i x, ∑ p, ‖v i x p‖ ^ 2 = 1)
    (hrec : ∀ i f, f ∈ C i → ∀ u w, f u ≠ f w →
      KrausRecordWitness (W := W) (E := E) T v i u w)
    (hstep : ∀ a i j u w,
      KrausEvolutionWitness (W := W) (E := E) T v i j u w
        (M a i j u + offset a i) (M a i j w + offset a i))
    [∀ i, Fintype (leastRows C M i →ₗ[K] K)] :
    ∀ i, Fintype.card K ^ Module.finrank K (leastRows C M i) ≤
      Module.finrank ℂ (H i) := by
  apply strong_quantum_dimension_core C M offset
    (fun i x => ensembleSupport (v i x))
  · intro i x
    obtain ⟨p,hp⟩ := normalized_ensemble_nonzero (v i x) (hn i x)
    exact ⟨v i x p, Submodule.subset_span ⟨p,rfl⟩,hp⟩
  · intro i f hf u w h
    exact krausRecordWitness_orthogonal T v i u w (hrec i f hf u w h)
  · intro a i j u w h
    obtain ⟨r,s,t,L,hr,hu,hw⟩ := hstep a i j u w
    exact exact_product_evolution_backward L (T j) (T i) _ _ r _ _ s t
      (normalized_ensemble_nonzero r hr) hu hw h

end DimensionBridge

end Nightfall.GSP.Quantum
