import FrozenApplications

namespace Nightfall.BinaryCharacterV1.Frozen
open Finset MeasureTheory
open scoped BigOperators InnerProductSpace
open Nightfall.BinaryCharacterV1
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.TensorCharacterV12.Wave4
noncomputable section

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
