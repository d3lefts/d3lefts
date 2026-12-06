import GSPActivationCyclic
import GSPAffineInformation

namespace Nightfall.GSP.Activation

open scoped BigOperators
open Nightfall.GSP.AffineInformation Nightfall.GEv6

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Coords (I : Type) := Sum Bool I → F

def vector (s : State I) : Coords I
  | .inl false => s.a
  | .inl true => s.b
  | .inr i => s.x i

def plantFrom (c : F) (v : Coords I) : State I :=
  ⟨c,v (.inl false),v (.inl true),fun i => v (.inr i)⟩

theorem vector_plantFrom (c : F) (v : Coords I) :
    vector (plantFrom c v)=v := by
  funext j
  cases j with
  | inl b => cases b <;> rfl
  | inr i => rfl

theorem plantFrom_vector (s : State I) :
    plantFrom s.c (vector s)=s := by cases s; rfl

def dot (r : Coords I) : Coords I →ₗ[F] F where
  toFun v := ∑ j,r j*v j
  map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    change (∑ j, r j * (a * x j)) = a * ∑ j, r j * x j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- This is D_h itself, not a symbolic rank parameter. -/
def Dmap (σ : I ≃ I) (head : I) (m : ℕ → Action) (τ : ℕ) :
    Coords I →ₗ[F] (Fin τ → F) where
  toFun v t := dot (Drow σ head m t.val) v
  map_add' := by intro x y; funext t; exact map_add _ _ _
  map_smul' := by intro a x; funext t; exact map_smul _ _ _

def branchEmbed : (Bool → F) →ₗ[F] Coords I where
  toFun b
    | .inl i => b i
    | .inr _ => 0
  map_add' := by intro x y; funext i; cases i <;> rfl
  map_smul' := by intro a x; funext i; cases i <;> simp

def microProj : Coords I →ₗ[F] (I → F) where
  toFun v i := v (.inr i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def branchDmap (σ : I ≃ I) (head : I) (m : ℕ → Action) (τ : ℕ) :
    (Bool → F) →ₗ[F] (Fin τ → F) :=
  (Dmap σ head m τ).comp branchEmbed

theorem dot_rowEval (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (s z : State I) (t : ℕ) :
    dot (Drow σ head m t) (vector s-vector z)=rowEval σ head m s z t := by
  classical
  change (∑ j : Sum Bool I, Drow σ head m t j * (vector s-vector z) j) = _
  unfold rowEval
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, Drow, vector, Pi.sub_apply, one_mul]
  have h (j : ℕ) :
      (∑ i : I, (1+(1-(m t).g)*(1-(m j).u))*
        (if orbit σ j head=i then 1 else 0)*(s.x i-z.x i)) =
      (1+(1-(m t).g)*(1-(m j).u))*deltaX s z (orbit σ j head) := by
    simp [deltaX,Finset.mul_sum,eq_comm, mul_ite,ite_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [h] <;> ring

theorem kernel_iff_rows (σ : I ≃ I) (head : I) (m : ℕ → Action)
    (τ : ℕ) (s z : State I) :
    vector s-vector z ∈ LinearMap.ker (Dmap σ head m τ) ↔
      ∀ t<τ,rowEval σ head m s z t=0 := by
  change Dmap σ head m τ (vector s-vector z)=0 ↔ _
  constructor
  · intro h t ht
    have he := congrFun h ⟨t,ht⟩
    change dot (Drow σ head m t) (vector s-vector z)=0 at he
    rw [dot_rowEval] at he
    exact he
  · intro h
    funext t
    exact (dot_rowEval σ head m s z t.val).trans (h _ t.isLt)

/-- An exact equivalence between the entire actual adaptive transcript
fiber and the kernel of its concrete matrix. The center is fixed and
all microscopic and branch coordinates are retained. -/
noncomputable def causalKernelEquiv (σ : I ≃ I) (head : I)
    (π : List F → Action) (z : State I) (τ : ℕ) :
    {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c=
      (policyTraj σ head π z t).1.c} ≃
    LinearMap.ker (Dmap σ head (recordedAction σ head π z) τ) where
  toFun s := ⟨vector s.val-vector z,
    (kernel_iff_rows σ head _ τ s.val z).mpr
      ((causal_fiber_iff σ head π s.val z τ).mp s.property).2⟩
  invFun v := ⟨plantFrom z.c (v.val+vector z),by
    apply (causal_fiber_iff σ head π _ z τ).mpr
    refine ⟨rfl,?_⟩
    apply (kernel_iff_rows σ head _ τ _ z).mp
    rw [vector_plantFrom,add_sub_cancel_right]
    exact v.property⟩
  left_inv s := by
    apply Subtype.ext
    change plantFrom z.c ((vector s.val-vector z)+vector z)=s.val
    rw [sub_add_cancel]
    rw [← ((causal_fiber_iff σ head π s.val z τ).mp s.property).1]
    exact plantFrom_vector s.val
  right_inv v := by
    apply Subtype.ext
    change vector (plantFrom z.c (v.val+vector z))-vector z=v.val
    rw [vector_plantFrom,add_sub_cancel_right]

/-- Projection of the matrix kernel onto microscopic coordinates. -/
def kernelMicro (D : Coords I →ₗ[F] (Fin τ → F)) :
    LinearMap.ker D →ₗ[F] (I → F) :=
  microProj.comp (LinearMap.ker D).subtype

/-- Exactly the branch-only kernel is the kernel of the microscopic
projection on ker D. This is the missing projected-fiber rank law. -/
noncomputable def branchKernelEquiv (D : Coords I →ₗ[F] (Fin τ → F)) :
    LinearMap.ker (D.comp branchEmbed) ≃ₗ[F] LinearMap.ker (kernelMicro D) where
  toFun b := ⟨⟨branchEmbed b.val,b.property⟩,by funext i; rfl⟩
  invFun v := ⟨fun j => v.val.val (.inl j),by
    have hz : ∀ i : I,v.val.val (.inr i)=0 := fun i =>
      congrFun v.property i
    have he : branchEmbed (fun j => v.val.val (.inl j))=v.val.val := by
      funext j
      cases j with
      | inl j => rfl
      | inr i => exact (hz i).symm
    change D (branchEmbed _)=0
    rw [he]
    exact v.val.property⟩
  left_inv b := by apply Subtype.ext; rfl
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j with
    | inl b => rfl
    | inr i => exact (congrFun v.property i).symm
  map_add' := by
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    change branchEmbed (a.val+b.val)=branchEmbed a.val+branchEmbed b.val
    exact map_add _ _ _
  map_smul' := by
    intro c a
    apply Subtype.ext
    apply Subtype.ext
    change branchEmbed (c • a.val)=c • branchEmbed a.val
    exact map_smul _ _ _

theorem coordinate_dim : Module.finrank F (Coords I)=Fintype.card I+2 := by
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_bool]
  omega

theorem branch_dim : Module.finrank F (Bool → F)=2 := by
  simp [Module.finrank_fintype_fun_eq_card]

theorem kernel_dimensions (D : Coords I →ₗ[F] (Fin τ → F)) :
    Module.finrank F (LinearMap.ker D)+Module.finrank F (LinearMap.range D)=
      Fintype.card I+2 ∧
    Module.finrank F (LinearMap.range (kernelMicro D))+
      (2-Module.finrank F (LinearMap.range (D.comp branchEmbed)))=
      Module.finrank F (LinearMap.ker D) := by
  have hD := LinearMap.finrank_range_add_finrank_ker D
  rw [coordinate_dim] at hD
  have hB := LinearMap.finrank_range_add_finrank_ker (D.comp branchEmbed)
  rw [branch_dim] at hB
  have hP := LinearMap.finrank_range_add_finrank_ker (kernelMicro D)
  have he := (branchKernelEquiv D).finrank_eq
  refine ⟨by omega,?_⟩
  omega

theorem kernel_rank_laws (D : Coords I →ₗ[F] (Fin τ → F)) :
    Module.finrank F (LinearMap.ker D)=
      Fintype.card I+2-Module.finrank F (LinearMap.range D) ∧
    Module.finrank F (LinearMap.range (kernelMicro D))+
      Module.finrank F (LinearMap.range D)=
      Fintype.card I+Module.finrank F (LinearMap.range (D.comp branchEmbed)) ∧
    Module.finrank F (LinearMap.ker (D.comp branchEmbed))=
      2-Module.finrank F (LinearMap.range (D.comp branchEmbed)) := by
  obtain ⟨hD,hP⟩ := kernel_dimensions D
  have hB := LinearMap.finrank_range_add_finrank_ker (D.comp branchEmbed)
  rw [branch_dim] at hB
  omega

theorem dot_linear_row (v : Coords I) :
    ∃ f : Coords I →ₗ[F] F, ∀ r,f r=dot r v := by
  refine ⟨dot v,?_⟩
  intro r
  unfold dot
  apply Finset.sum_congr rfl
  intro j hj
  ring

noncomputable def rowMatrixRank (σ : I ≃ I) (head : I) (m : ℕ → Action) (τ : ℕ) : ℕ :=
  Module.finrank F (LinearMap.range (Dmap σ head m τ))

/-- Rank upper bound by the explicit charged-generator span. The map
using the finite generator set is constructed and compared by kernels. -/
theorem rank_le_generators (σ : I ≃ I) (head : I) (m : ℕ → Action) (τ : ℕ) :
    rowMatrixRank σ head m τ≤(generators σ head m τ).card := by
  classical
  let G := generators σ head m τ
  let E : Coords I →ₗ[F] (↥G → F) :=
    { toFun := fun v r => dot r.val v
      map_add' := by intro x y; funext r; exact map_add _ _ _
      map_smul' := by intro a x; funext r; exact map_smul _ _ _ }
  have hk : LinearMap.ker E≤LinearMap.ker (Dmap σ head m τ) := by
    intro v hv
    change Dmap σ head m τ v=0
    funext t
    obtain ⟨f,hf⟩ := dot_linear_row v
    have hz : Submodule.span F (↑G : Set (Coords I))≤LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro r hr
      change f r=0
      rw [hf]
      exact congrFun (show E v=0 from hv) ⟨r,hr⟩
    exact (hf _).symm.trans (hz (Drow_mem_span_generators σ head m τ t.val t.isLt))
  have hE := LinearMap.finrank_range_add_finrank_ker E
  have hD := LinearMap.finrank_range_add_finrank_ker (Dmap σ head m τ)
  have hker := Submodule.finrank_mono hk
  have hr : Module.finrank F (LinearMap.range E)≤G.card := by
    have h := Submodule.finrank_le (LinearMap.range E)
    simpa [Module.finrank_fintype_fun_eq_card] using h
  change Module.finrank F (LinearMap.range (Dmap σ head m τ)) ≤ G.card
  omega

theorem rank_budget (σ : I ≃ I) (head : I) (m : ℕ → Action) (τ B : ℕ)
    (hB : (chargedU m τ).card+(chargedG m τ).card≤B) :
    rowMatrixRank σ head m τ≤1+B ∧
    rowMatrixRank σ head m τ≤τ ∧
    rowMatrixRank σ head m τ≤Fintype.card I+2 := by
  have h1 := rank_le_generators σ head m τ
  have h2 := generators_card_bound σ head m τ
  have ht := Submodule.finrank_le (LinearMap.range (Dmap σ head m τ))
  have hd := LinearMap.finrank_range_add_finrank_ker (Dmap σ head m τ)
  rw [coordinate_dim] at hd
  have ht' : Module.finrank F (LinearMap.range (Dmap σ head m τ))≤τ := by
    simpa [Module.finrank_fintype_fun_eq_card] using ht
  unfold rowMatrixRank at *
  omega

theorem field_space_card {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Nat.card V=2^Module.finrank F V := by
  classical
  let e := (Module.finBasis F V).equivFun
  rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- Cardinality of the actual full posterior support, for any causal
policy and any feasible reference state. Exact rank-nullity gives
the manuscript exponent, not just a lower or upper bound. -/
theorem causal_full_card (σ : I ≃ I) (head : I) (π : List F → Action)
    (z : State I) (τ : ℕ) :
    Nat.card {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c=
      (policyTraj σ head π z t).1.c} =
    2^(Fintype.card I+2-rowMatrixRank σ head (recordedAction σ head π z) τ) := by
  rw [Nat.card_congr (causalKernelEquiv σ head π z τ),field_space_card,
    (kernel_rank_laws (Dmap σ head (recordedAction σ head π z) τ)).1]
  rfl

/-- A fiber of a linear map on a finite vector space is a translate of
the kernel, giving constant multiplicity for projected posterior states. -/
noncomputable def linearFiberEquiv {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (z : V) :
    LinearMap.ker f ≃ {x : V // f x=f z} where
  toFun k := ⟨z+k.val,by rw [map_add,k.property,add_zero]⟩
  invFun x := ⟨x.val-z,by change f (x.val-z)=0; rw [map_sub,x.property,sub_self]⟩
  left_inv k := by
    apply Subtype.ext
    change z+k.val-z=k.val
    abel
  right_inv x := by
    apply Subtype.ext
    change z+(x.val-z)=x.val
    abel

/-- The two remaining posterior multiplicities in Theorem 8.4.
Microscopic labels are an affine translate of the image of kernelMicro;
each branch fiber has exactly the same cardinality. -/
theorem projected_card_laws (D : Coords I →ₗ[F] (Fin τ → F)) :
    Nat.card (LinearMap.range (kernelMicro D))=
      2^(Fintype.card I+Module.finrank F (LinearMap.range (D.comp branchEmbed))-
        Module.finrank F (LinearMap.range D)) := by
  rw [field_space_card]
  congr 1
  have h := (kernel_rank_laws D).2.1
  omega

theorem branch_fiber_card (D : Coords I →ₗ[F] (Fin τ → F))
    (z : LinearMap.ker D) :
    Nat.card {x : LinearMap.ker D // kernelMicro D x=kernelMicro D z} =
      2^(2-Module.finrank F (LinearMap.range (D.comp branchEmbed))) := by
  rw [←Nat.card_congr (linearFiberEquiv (kernelMicro D) z),
    ←Nat.card_congr (branchKernelEquiv D).toEquiv,field_space_card,
    (kernel_rank_laws D).2.2]

end Nightfall.GSP.Activation
