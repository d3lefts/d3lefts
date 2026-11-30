import NegativeControl

/-! Fixed author-side statement texts for the v1 replay, not reflected theorem types. -/
namespace Nightfall.BinaryCharacterV1.Frozen
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
open Nightfall.BinaryCharacterV1
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.TensorCharacterV12.Wave4
noncomputable section

def universal_projection_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I → V) (d : ℕ),
    ProjectionClaim a d

def actual_anchored_locality_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} (rows : I → PureRow q L) (E B : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E)
    (hB : B.Nonempty) (hBE : B ⊂ E),
    (varying rows E \ varying rows B).card ≤ E.card-B.card-1

def actual_circuit_locality_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} (rows : I → PureRow q L) (E : Finset I)
    (hE : IsMinimalZeroCircuit (fun i => pureTensor (rows i)) E),
    (varying rows E).card+2≤E.card

def tensor_upper_terminal_claim : Prop :=
  ∀ (q L d : ℕ),
    TensorUpperClaim q L d

def tensor_lower_terminal_claim : Prop :=
  ∀ (q L d : ℕ),
    TensorLowerClaim q L d

def tensor_fiber_depth_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} {d : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d),
    K (fun i=>pureTensor (rows i)) d≤tensorDepthConstant q d*L^(d-1)

def degree_zero_no_reads_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (p : Poly I E) (hp : Degree 0 p),
    sourceRisk a p (constantPoly (p ∅))=0

def bound_zero_no_reads_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (p : Poly I E) (hb : Bounded p 0),
    sourceRisk a p (constantPoly (0:E))=0

def mean_no_reads_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (p : Poly I E),
    let μ : E := (Fintype.card (Secret V):ℝ)⁻¹ • ∑ s : Secret V,evaluate p (source a s)
    sourceRisk a p (constantPoly μ)=
      (∑ s : Secret V,‖evaluate p (source a s)-μ‖^2)/(Fintype.card (Secret V):ℝ)

def scalar_root_unconditional_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I],
    ScalarRootClaim (I:=I)

def scalar_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I → V) (d Q : ℕ),
    ScalarClaim a d Q

def exists_top_set_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) (Q : ℕ) (hq : Q ≤ Fintype.card I),
    ∃ J : Finset I, J.card=Q ∧ ∀ i ∈ J, ∀ k ∉ J, v k ≤ v i

def top_tail_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) (J : Finset I) (Q : ℕ) (Γ : ℝ)
    (hQ : 0 < Q) (hcard : J.card=Q) (hsmall : Q < Fintype.card I)
    (hn : ∀ i, 0 ≤ v i) (hbudget : (∑ i,v i) ≤ Γ)
    (horder : ∀ i ∈ J, ∀ k ∉ J, v k ≤ v i),
    (∑ i ∈ univ \ J,(v i)^2) ≤ Γ^2/(4*Q)

def scalar_at_risk_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (p : Poly I ℝ) (d : ℕ) (B η : ℝ)
    (hd : 0<d) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B),
    ∃ J : Finset I, ∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧ Degree d g ∧ sourceRisk a p g≤η

def hilbert_rank_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (d Q r : ℕ),
    HilbertRankClaim a d Q r

def bounded_scalar_acceptance_simulation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (p : Poly I ℝ) (d : ℕ)
    (hd : 0<d) (hp : Degree d p)
    (hb : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ),
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d)^2/(4*(ε^2*δ))⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>evaluate p (source a s)) (fun s=>clip01 (evaluate g (source a s))) ε≤δ

def hilbert_at_risk_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (p : Poly I E) (d r : ℕ)
    (P : E→ₗ[ℝ]E) (hd : 0<d) (hr : 0<r)
    (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B)
    (hrank : Module.finrank ℝ (LinearMap.range P)=r)
    (hP : ∀ x,P(P x)=P x) (horth : ∀ x y,inner ℝ (P x) (y-P y)=0)
    (hcontract : ∀ x,‖P x‖≤‖x‖),
    ∃ J : Finset I,∃ g : Poly I E,
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤covarianceTail a p P+η

def readEstimator_exact_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Finset I) (g : Poly I E)
    (hg : ∀ S,¬S⊆J→g S=0) (x : I→ℝ),
    readEstimator J g (fun i=>x i.val)=evaluate g x


def tensor_depth_lower_comparison_claim : Prop :=
  ∀ (q L d : ℕ)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) (hlarge : 2*(d-1)≤L),
    (L:ℝ)^(d-1)/(2^(d-1)*((d-1).factorial:ℝ))≤
      (K (fun row : PureRow q L=>pureTensor row) d:ℝ)

def dependent_four_fibers_claim : Prop :=
  ∀ {L : ℕ} (t₀ : PureRow 2 L),
    3^L-1 ≤
      ((univ : Finset (Finset (PureRow 2 (L+1)))).filter
        (fun S=>S.card=4 ∧ ¬primitive (pureTensor (q:=2) (L:=L+1)) S ∧
          frequency pureTensor S=pureTensor (prependRow (firstAxis (by decide)) t₀))).card

def leading_covariance_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a : I→V)
    (p : Poly I E) (d r : ℕ) (hd : 0<d) (hr : 0<r)
    (hrle : r≤Module.finrank ℝ E) (B η : ℝ) (hB : 0<B) (hη : 0<η)
    (hp : Degree d p) (hb : Bounded p B),
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (λ : Fin (Module.finrank ℝ E)→ℝ) (J : Finset I) (g : Poly I E),
      Antitone λ ∧ (∀ i,0≤λ i) ∧
      (∀ i,sourceCovariance a p (b i)=λ i • b i) ∧
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceRisk a p g≤(∑ i : Fin (Module.finrank ℝ E) with r≤i.val,λ i)+η

def sphereA_inv_sq_bound_claim : Prop :=
  ∀ (r : ℕ) (hr : 0<r),
    (sphereA r)⁻¹^2≤Real.pi*(r:ℝ)/2

def sphereA_inv_sq_lower_claim : Prop :=
  ∀ (r : ℕ) (hr : 0<r),
    Real.pi*(r:ℝ)^2/(2*((r:ℝ)+1))≤(sphereA r)⁻¹^2

def rank_tensor_budget_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L) (d r : ℕ) (hd : 1≤d) (hr : 0<r)
    (B η : ℝ) (hη : 0<η),
    (K (fun i=>pureTensor (rows i)) d:ℝ)*(D d*W d*B)^2/(4*(sphereA r)^2*η)≤
      (tensorDepthConstant q d:ℝ)*(D d*W d*B)^2*Real.pi/8*
        (r:ℝ)*(L:ℝ)^(d-1)/η

def tensor_mixed_scalar_terminal_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {q L : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (ω : OperatorState E) (P : Option I→Operator E) (U : ℕ→Operator E)
    (M : Operator E) (T : ℕ) (hT : 0<T) (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ),
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I)
        ⌈(tensorDepthConstant q (2*T):ℝ)*(D (2*T)*W (2*T))^2/4*
          (L:ℝ)^(2*T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>mixedAcceptance ω P U M T (source (fun i=>pureTensor (rows i)) s))
        (fun s=>clip01 (evaluate g (source (fun i=>pureTensor (rows i)) s))) ε≤δ

def zero_query_mixed_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (ω : OperatorState E) (P : Option I→Operator E)
    (U : ℕ→Operator E) (M : Operator E) (x : I→ℝ),
    mixedAcceptance ω P U M 0 x=ω.value M

def tensor_pure_amplitude_terminal_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {q L : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (P : Option I→E→ₗ[ℂ]E) (U : ℕ→E→ₗ[ℂ]E) (ψ : E)
    (M : Operator E) (T m : ℕ) (hT : 0<T) (hm : 0<m)
    (hrank : Module.finrank ℂ (LinearMap.range M.toLinearMap)=m)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖≤‖x‖)
    (hψ : ‖ψ‖≤1) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ),
    ∃ (G : Type _) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (J : Finset I) (g : Poly I G),
      J.card≤min (Fintype.card I)
        ⌈(tensorDepthConstant q T:ℝ)*(D T*W T)^2*Real.pi*
          (m:ℝ)*(L:ℝ)^(T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>acceptance P U ψ M.toLinearMap T (source (fun i=>pureTensor (rows i)) s))
        (fun s=>min 1 (‖evaluate g (source (fun i=>pureTensor (rows i)) s)‖^2)) ε≤δ

def tensor_finite_density_terminal_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {q L : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
    (hq : 2≤q) (hL : 1≤L)
    (ρ : Operator E) (k : ℕ) (hρ : 0≤ρ) (hk : 0<k)
    (hrho : Module.finrank ℂ (LinearMap.range ρ.toLinearMap)=k)
    (htrace : ∀ b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap),densityTrace ρ b=1)
    (P : Option I→Operator E) (U : ℕ→Operator E) (M : Operator E)
    (T m : ℕ) (hT : 0<T) (hm : 0<m)
    (hrank : Module.finrank ℂ (LinearMap.range M.toLinearMap)=m)
    (hM : 0≤M) (h1 : M≤1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ),
    ∃ (G : Type _) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (J : Finset I) (g : Poly I G),
      J.card≤min (Fintype.card I)
        ⌈(tensorDepthConstant q T:ℝ)*(D T*W T)^2*Real.pi*
          (m:ℝ)*(k:ℝ)*(L:ℝ)^(T-1)/(ε^2*δ)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      ∀ b : OrthonormalBasis (Fin k) ℂ (LinearMap.range ρ.toLinearMap),
      sourceBad (fun i=>pureTensor (rows i))
        (fun s=>∑ i,(inner ℂ (b i : E)
          (ρ ((star (circuitOperator P U T (source (fun i=>pureTensor (rows i)) s))*
            M*circuitOperator P U T (source (fun i=>pureTensor (rows i)) s)) (b i : E)))).re)
        (fun s=>min 1 (‖evaluate g (source (fun i=>pureTensor (rows i)) s)‖^2)) ε≤δ

def amplitude_covariance_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (p : Poly I E)
    (d r : ℕ) (P : E→ₗ[ℝ]E) (hd : 0<d) (hr : 0<r)
    (hp : Degree d p) (hb : Bounded p 1)
    (hrank : Module.finrank ℝ (LinearMap.range P)=r)
    (hP : ∀ x,P(P x)=P x) (horth : ∀ x y,inner ℝ (P x) (y-P y)=0)
    (hcontract : ∀ x,‖P x‖≤‖x‖) (η ε δ : ℝ)
    (hη : 0<η) (hε : 0<ε) (hδ : 0<δ)
    (htail : covarianceTail a p P+η≤ε^2*δ/4),
    ∃ J : Finset I,∃ g : Poly I E,
      J.card≤min (Fintype.card I)
        ⌈(K a d:ℝ)*(D d*W d)^2/(4*(sphereA r)^2*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      sourceBad a (fun s=>‖evaluate p (source a s)‖^2)
        (fun s=>min 1 (‖evaluate g (source a s)‖^2)) ε≤δ

def zero_image_effect_claim : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (M : Operator E)
    (h : LinearMap.range M.toLinearMap=⊥),
    M=0

def pure_complement_bad_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (a : I→V) (P : Option I→Operator E) (U : ℕ→Operator E)
    (ψ : E) (M : Operator E) (T : ℕ) (hψ : ‖ψ‖=1)
    (hP : ∀ (x : E) i j,i≠j→inner ℂ (P i x) (P j x)=0)
    (hsum : ∀ x,∑ i,P i x=x) (hU : ∀ j x,‖U j x‖=‖x‖)
    (g : Secret V→ℝ) (ε : ℝ),
    sourceBad a
      (fun s=>acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
        ψ (1-M).toLinearMap T (source a s))
      (fun s=>1-g s) ε =
    sourceBad a
      (fun s=>acceptance (fun i=>(P i).toLinearMap) (fun i=>(U i).toLinearMap)
        ψ M.toLinearMap T (source a s)) g ε


def small_degree_projection_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (hi : Function.Injective a)
    (hn : ∀ i,a i≠0) (p : Poly I E) (d : ℕ) (hd : d≤2) (hp : Degree d p),
    project a d p=p

def affine_projection_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : I→V) (d : ℕ) (z : I→ℝ) (hz : SignCube z)
    (p : Poly I E) (hp : Degree d p),
    Degree d (affineProject a d z p) ∧
    primitivePolynomial a (affineProject a d z p) ∧
    affineProject a d z (affineProject a d z p)=affineProject a d z p ∧
    (∀ s, evaluate (affineProject a d z p) (fun i=>z i*source a s i)=
      evaluate p (fun i=>z i*source a s i)) ∧
    (∀ B,Bounded p B→Bounded (affineProject a d z p) (W d*B))

def layer_commute_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (j k : ℕ) (S R : Finset I),
    compose (layer a j) (layer a k) S R=compose (layer a k) (layer a j) S R

def W_exp_square_claim : Prop :=
  ∀ (d : ℕ),
    W d≤(12:ℝ)^(d*d)

def connected_varying_bound_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} (rows : I → PureRow q L)
    (hcon : Connected (fun i => pureTensor (rows i))) [Nonempty I],
    (varying rows (univ : Finset I)).card + 1 ≤
      rowRank (fun i => pureTensor (rows i))

def transfer_at_risk_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (p : Poly I ℝ) (d : ℕ) (hd : 0<d)
    (hp : Degree d p) (hp01 : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (η : ℝ) (hη : 0<η),
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) ⌈(K a d:ℝ)*(D d*W d)^2/(4*η)⌉₊ ∧
      (∀ S,¬S⊆J→g S=0) ∧
      ∀ ν : Law (SignAssignment I),
        (∀ Δ, DiscrepancyBound (characterLaw a) ν (2*d) Δ →
          expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)
          ≤η+(1+W d)^2*Δ) ∧
        (expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)
          ≤η+tvPositive (characterLaw a) ν) ∧
        (∀ D0,0≤D0→(∀ x,ν.weight x≤D0*(characterLaw a).weight x) →
          expect ν (fun x=>(evaluate p (toSigns x)-clip01 (evaluate g (toSigns x)))^2)≤D0*η)

def tv_event_sup_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (μ ν : Law I),
    IsGreatest {r : ℝ | ∃ S : Finset I,r=|∑ i∈S,(ν.weight i-μ.weight i)|} (tvPositive μ ν)

def discrepancy_is_bound_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (μ ν : Law (SignAssignment I)) (k : ℕ),
    DiscrepancyBound μ ν k (discrepancy μ ν k)

def matched_loss_expect_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (μ ν : Law (SignAssignment I)) (d : ℕ)
    (h : ∀ S : Finset I,S.card≤2*d→
      expect μ (fun x=>cubeMonomial S (toSigns x))=
      expect ν (fun x=>cubeMonomial S (toSigns x)))
    (p g : Poly I ℝ) (hp : Degree d p) (hg : Degree d g),
    expect μ (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)=
      expect ν (fun x=>(evaluate p (toSigns x)-evaluate g (toSigns x))^2)

def degree_zero_clipped_transfer_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] (p : Poly I ℝ) (hp : Degree 0 p)
    (hb : ∀ x,SignCube x→evaluate p x∈Set.Icc (0:ℝ) 1)
    (ν : Law (SignAssignment I)),
    expect ν (fun x=>(evaluate p (toSigns x)-clip01 (p ∅))^2)=0

def high_distance_K_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (d : ℕ)
    (h : ∀ S : Finset I, S.Nonempty → S.card≤2*d → frequency a S≠0),
    K a d=1

def high_distance_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (p : Poly I ℝ) (d Q : ℕ)
    (hd : 0<d) (hQ : 0<Q) (B : ℝ) (hp : Degree d p) (hb : Bounded p B)
    (hdist : ∀ S : Finset I,S.Nonempty→S.card≤2*d→frequency a S≠0),
    ∃ J : Finset I,∃ g : Poly I ℝ,
      J.card≤min (Fintype.card I) Q ∧
      (∀ S,¬S⊆J→g S=0) ∧ sourceRisk a p g≤(D d*B)^2/(4*Q)

def span_reads_determine_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (A B : Finset I)
    (hspan : Submodule.span (ZMod 2) (Set.range (fun i:A=>a i.val))≤
      Submodule.span (ZMod 2) (Set.range (fun i:B=>a i.val)))
    (s t : Secret V) (h : ∀ i∈B,source a s i=source a t i),
    ∀ i∈A,source a s i=source a t i

def source_fiber_card_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (a : I→V) (s t : Secret V),
    (univ.filter (fun u : Secret V=>source a u=source a s)).card =
      (univ.filter (fun u : Secret V=>source a u=source a t)).card

end
end Nightfall.BinaryCharacterV1.Frozen
