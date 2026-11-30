import NegativeControl

namespace Nightfall.BinaryCharacterV1.Frozen
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
open Nightfall.BinaryCharacterV1
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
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
  ∀ {I : Type*} [Fintype I] [DecidableEq I] {q L : ℕ} (rows : I→PureRow q L) (hi : Function.Injective rows)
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
    let μ : E

def scalar_root_unconditional_claim : Prop :=
  ∀ {I : Type*} [Fintype I] [DecidableEq I],
    ScalarRootClaim (I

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

end
end Nightfall.BinaryCharacterV1.Frozen
