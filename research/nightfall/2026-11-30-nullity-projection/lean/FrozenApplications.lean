import FrozenCore

namespace Nightfall.BinaryCharacterV1.Frozen
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
open Nightfall.BinaryCharacterV1
noncomputable section

def tensor_depth_lower_comparison_claim : Prop :=
  ∀ (q L d : ℕ)
    (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) (hlarge : 2*(d-1)≤L),
    (L:ℝ)^(d-1)/(2^(d-1)*((d-1).factorial:ℝ))≤
      (K (fun row : PureRow q L=>pureTensor row) d:ℝ)

def dependent_four_fibers_claim : Prop :=
  ∀ {L : ℕ} (t₀ : PureRow 2 L),
    3^L-1 ≤
      ((univ : Finset (Finset (PureRow 2 (L+1)))).filter
        (fun S=>S.card=4 ∧ ¬primitive (pureTensor (q

def leading_covariance_observation_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E] (a : I→V)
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

end
end Nightfall.BinaryCharacterV1.Frozen
