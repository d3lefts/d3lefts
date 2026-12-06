import GSPManuscriptStatementsA
import GSPHandoff

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GSP.Information Nightfall.GSP.AffineInformation

noncomputable section

section LinearMemory
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
variable {A : Type}

/-- Feasibility counts actual encoders into fixed-width field registers,
with no linearity assumption on competing encoders or their updates. -/
def StrongWidths (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) (b : I → ℕ) : Prop :=
  ∃ (Z : I → Type) (inst : ∀ i, Fintype (Z i)) (e : (i : I) → X i → Z i),
    Encodes C M offset e ∧ ∀ i, @Fintype.card (Z i) (inst i) ≤ Fintype.card K ^ b i

/-- Exact local representation, including the total fixed-width cost
and the proper-projection criterion (Theorem 3.1). -/
def LocalMinimum31 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) : Prop :=
  let v := fun i => Module.finrank K (leastRows C M i)
  (∀ (Z : I → Type) [∀ i, Fintype (Z i)] (e : (i : I) → X i → Z i),
    Encodes C M offset e → ∀ i, Fintype.card K ^ v i ≤ Fintype.card (Z i)) ∧
  Encodes C M offset (fun i => rowEvalMap (leastRows C M i)) ∧
  (∀ i, Nat.card (leastRows C M i →ₗ[K] K) = Fintype.card K ^ v i) ∧
  (∀ b, StrongWidths C M offset b ↔ ∀ i, v i ≤ b i) ∧
  IsLeast {w : ℕ | ∃ b, StrongWidths C M offset b ∧ w = ∑ i, b i} (∑ i,v i) ∧
  ((∃ b, StrongWidths C M offset b ∧ (∑ i,b i) < ∑ i,Module.finrank K (X i)) ↔
    (∑ i,v i) < ∑ i,Module.finrank K (X i)) ∧
  (∀ a i (x : Plant X),
    rowEvalMap (leastRows C M i) (networkStep M offset a x i) =
      (∑ j, blockReduced M (leastRows C M) (leastRows_admissible C M).2 a i j
        (rowEvalMap (leastRows C M j) (x j))) +
      rowEvalMap (leastRows C M i) (offset a i)) ∧
  (∀ a i j, M a i j = 0 →
    blockReduced M (leastRows C M) (leastRows_admissible C M).2 a i j = 0)

/-- The three controlled linear predictive and homomorphic alphabet
minima, against arbitrary encoders. The weak dynamics use only the
current local labels and representatives of their own fibers. -/
def ThreeTierMemory36 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) : Prop :=
  let W := predictRows C M
  let P := localRows C M
  (∀ (Z : Type) [Fintype Z] (e : Plant X → Z), Function.Surjective e →
    ∀ (predict : Z → List A → ((i : I) → (C i →ₗ[K] K))),
    (∀ x w, predict (e x) w = record C (run (networkStep M offset) w x)) →
    Fintype.card K ^ Module.finrank K W ≤ Fintype.card Z) ∧
  (∀ (Z : I → Type) [∀ i, Fintype (Z i)] (e : (i : I) → X i → Z i),
    (∀ i, Function.Surjective (e i)) →
    ∀ (predict : Plant Z → List A → ((i : I) → (C i →ₗ[K] K))),
    (∀ x w, predict (fun i => e i (x i)) w = record C (run (networkStep M offset) w x)) →
    ∀ i, Fintype.card K ^ Module.finrank K (P i) ≤ Fintype.card (Z i)) ∧
  Nat.card (W →ₗ[K] K) = Fintype.card K ^ Module.finrank K W ∧
  (∀ i, Nat.card (P i →ₗ[K] K) = Fintype.card K ^ Module.finrank K (P i)) ∧
  (∀ i, P i ≤ leastRows C M i) ∧
  (∃ next : A → (W →ₗ[K] K) → (W →ₗ[K] K),
    ∃ out : (W →ₗ[K] K) → ((i : I) → (C i →ₗ[K] K)),
      (∀ a x, next a (rowEvalMap W x) = rowEvalMap W (networkStep M offset a x)) ∧
      (∀ x, out (rowEvalMap W x) = record C x)) ∧
  (∃ rep : (i : I) → (P i →ₗ[K] K) → X i,
    (∀ i z,rowEvalMap (P i) (rep i z)=z) ∧
    ∀ w x, weakOut (record C) rep
      (run (weakStep (networkStep M offset) (fun i => rowEvalMap (P i)) rep) w
        (fun i => rowEvalMap (P i) (x i))) =
      record C (run (networkStep M offset) w x))

variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

/-- The uniform-law decomposition, explicitly in field-symbol units. -/
def InformationDecomposition37 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] : Prop :=
  let cw := conditionalWyner (rowEvalMap (predictRows C M)) (uniform (Plant X)) /
    Real.log (Fintype.card K)
  cw = (∑ i,(Module.finrank K (localRows C M i) : ℝ)) -
      Module.finrank K (predictRows C M) ∧
  (∑ i,(Module.finrank K (leastRows C M i) : ℝ)) -
      Module.finrank K (predictRows C M) =
    cw + ∑ i,((Module.finrank K (leastRows C M i) : ℝ) -
      Module.finrank K (localRows C M i))

/-- The nonuniform information identity, including the actual
conditional entropy of the tuple of local predictive labels. -/
def NonuniformInformation71 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] : Prop :=
  ∀ (p : (i : I) → X i → ℝ), (∀ i x,0 ≤ p i x) → (∀ i,∑ x,p i x=1) →
    let z := fun x : Plant X => fun i => rowEvalMap (localRows C M i) (x i)
    let y := rowEvalMap (predictRows C M)
    let q := prodMass p
    let Hcond := ∑ a, sliceMass y q a * entropy (sliceMass z (conditionalMass y q a))
    conditionalWyner y q = Hcond ∧
    Hcond = (∑ i,entropy (sliceMass (rowEvalMap (localRows C M i)) (p i))) -
      entropy (sliceMass y q)

end LinearMemory

def LocalMinimum31Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X),
    LocalMinimum31 C M offset

def ThreeTierMemory36Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X),
    ThreeTierMemory36 C M offset

def InformationDecomposition37Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)],
    InformationDecomposition37 C M offset

def NonuniformInformation71Claim : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    {A : Type} (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)],
    NonuniformInformation71 C M offset

open Nightfall.GSP.Activation

section Trajectory

/-- In the printed cyclic arrival-order coordinates, d(h) is the number
of distinct residue classes of useful activations; equality of record
histories also implies equality of all policy actions. -/
def CyclicTranscript83 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (τ : ℕ) (π : List Activation.F → Action)
    (z : State (Fin n)),
    let σ := cycle n hn
    let head := cycleHead n hn
    let m := recordedAction σ head π z
    ((useful σ head m τ).image Fin.val =
      (((Finset.range (τ-1)).filter (fun j => (m j).u = 1)).image (fun j => j % n))) ∧
    ∀ s : State (Fin n), history σ head π τ s = history σ head π τ z →
      ∀ t ≤ τ, recordedAction σ head π s t = m t

/-- Exact posterior, information, guessing optimum and recovery
threshold for the actual one-trajectory cancellation-breaking interface. -/
def SingleTrajectory83 : Prop :=
  ∀ (n τ B : ℕ) (hn : 0 < n) (hτ : 1 ≤ τ),
    let σ := cycle n hn
    let head := cycleHead n hn
    (∀ (π : List Activation.F → Action) (z : State (Fin n)),
      (∀ t < τ,(recordedAction σ head π z t).g=0) →
      let h := history σ head π τ
      let S := useful σ head (recordedAction σ head π z) τ
      let d := S.card
      let p := conditionalMass h (uniform (State (Fin n))) (h z)
      (∀ x : Fin n → Activation.F,
        sliceMass State.x p x =
          if ∀ i ∈ S, x i=z.x i then ((2:ℝ)^(n-d))⁻¹ else 0) ∧
      (targetSet h State.x (h z)).card = 2^(n-d) ∧
      (∀ s, p s = if h s=h z then ((2:ℝ)^(n-d+1))⁻¹ else 0) ∧
      fiberCard h (h z) = 2^(n-d+1) ∧
      entropy (sliceMass State.x p) / Real.log 2 = (n-d:ℕ)) ∧
    (∀ (R : Type) [Fintype R] (π : R → List Activation.F → Action)
      (p : R → ℝ), (∀ r,0 ≤ p r) → (∑ r,p r=1) →
      (∀ r (s : State (Fin n)),∀ t < τ,(recordedAction σ head (π r) s t).g=0) →
      (∑ r,p r*(entropy (sliceMass (State.x : State (Fin n) → Fin n → Activation.F)
        (uniform (State (Fin n)))) -
        ∑ y,sliceMass (history σ head (π r) τ) (uniform (State (Fin n))) y *
          entropy (sliceMass State.x (conditionalMass (history σ head (π r) τ)
            (uniform (State (Fin n))) y)))) / Real.log 2 =
      ∑ r,p r*(∑ y,sliceMass (history σ head (π r) τ) (uniform (State (Fin n))) y *
        (usefulAt σ head (π r) τ y:ℝ))) ∧
    (let p := ((2:ℝ)^(n-min B (min n (τ-1))))⁻¹;
      (∀ (π : List Activation.F → Action),
        (∀ s : State (Fin n),∀ t < τ,(recordedAction σ head π s t).g=0) →
        (∀ s : State (Fin n),(chargedU (recordedAction σ head π s) τ).card ≤ B) →
        ∀ guess : (Fin (τ+1) → Activation.F) → (Fin n → Activation.F),
          targetSuccess (history σ head π τ) State.x guess ≤ p) ∧
      (∃ (π : List Activation.F → Action) (guess : (Fin (τ+1) → Activation.F) → (Fin n → Activation.F)),
        (∀ s : State (Fin n),∀ t < τ,(recordedAction σ head π s t).g=0) ∧
        (∀ s : State (Fin n),(chargedU (recordedAction σ head π s) τ).card ≤ B) ∧
        targetSuccess (history σ head π τ) State.x guess=p)) ∧
    ((∃ (π : List Activation.F → Action) (guess : (Fin (τ+1) → Activation.F) → (Fin n → Activation.F)),
      (∀ s : State (Fin n),∀ t < τ,(recordedAction σ head π s t).g=0) ∧
      (∀ s : State (Fin n),(chargedU (recordedAction σ head π s) τ).card ≤ B) ∧
      targetSuccess (history σ head π τ) State.x guess=1) ↔ n ≤ B ∧ n+1 ≤ τ)

/-- Exact affine fiber of the actual matrix, with normalized posterior
probabilities and the three entropy identities of Theorem 8.4. -/
def FullTrajectory84 : Prop :=
  ∀ (n τ B : ℕ) (hn : 0 < n) (hτ : 1 ≤ τ),
    let σ := cycle n hn
    let head := cycleHead n hn
    (∀ (π : List Activation.F → Action) (z : State (Fin n)),
      let h := history σ head π τ
      let m := recordedAction σ head π z
      let D := Dmap σ head m τ
      let r := Module.finrank Activation.F (LinearMap.range D)
      let rb := Module.finrank Activation.F (LinearMap.range (D.comp branchEmbed))
      let p := conditionalMass h (uniform (State (Fin n))) (h z)
      (∀ s : State (Fin n), h s=h z ↔
        s.c=z.c ∧ vector s-vector z∈LinearMap.ker D) ∧
      (∀ s, p s = if h s=h z then ((2:ℝ)^(n+2-r))⁻¹ else 0) ∧
      fiberCard h (h z) = 2^(n+2-r) ∧
      entropy p / Real.log 2 = (n+2-r:ℕ) ∧
      entropy (sliceMass State.x p) / Real.log 2 = (n+rb-r:ℕ) ∧
      (∀ x, x∈targetSet h State.x (h z) →
        entropy (conditionalMass (fun s : State (Fin n) => (h s,s.x))
          (uniform (State (Fin n))) (h z,x)) / Real.log 2 = (2-rb:ℕ))) ∧
    (∀ (R : Type) [Fintype R] (π : R → List Activation.F → Action)
      (p : R → ℝ), (∀ r,0 ≤ p r) → (∑ r,p r=1) →
      (∑ r,p r*(entropy (uniform (State (Fin n))) -
        ∑ y,sliceMass (history σ head (π r) τ) (uniform (State (Fin n))) y *
          entropy (conditionalMass (history σ head (π r) τ)
            (uniform (State (Fin n))) y))) / Real.log 2 =
      1+∑ r,p r*(∑ y,sliceMass (history σ head (π r) τ)
        (uniform (State (Fin n))) y*(rankAt σ head (π r) τ y:ℝ))) ∧
    (let p := ((2:ℝ)^(n+1-min B (min (n+1) (τ-1))))⁻¹;
      (∀ (π : List Activation.F → Action),
        (∀ s : State (Fin n),
          (chargedU (recordedAction σ head π s) τ).card+
          (chargedG (recordedAction σ head π s) τ).card ≤ B) →
        ∀ guess : (Fin (τ+1) → Activation.F) → State (Fin n),
          success (history σ head π τ) guess ≤ p) ∧
      (∃ (π : List Activation.F → Action) (guess : (Fin (τ+1) → Activation.F) → State (Fin n)),
        (∀ s : State (Fin n),
          (chargedU (recordedAction σ head π s) τ).card+
          (chargedG (recordedAction σ head π s) τ).card ≤ B) ∧
        success (history σ head π τ) guess=p)) ∧
    ((∃ (π : List Activation.F → Action) (guess : (Fin (τ+1) → Activation.F) → State (Fin n)),
      (∀ s : State (Fin n),
        (chargedU (recordedAction σ head π s) τ).card+
        (chargedG (recordedAction σ head π s) τ).card ≤ B) ∧
      success (history σ head π τ) guess=1) ↔ n+1 ≤ B ∧ n+2 ≤ τ) ∧
    (n+2 ≤ τ →
      (chargedU (recoveryWord n) τ).card=n ∧
      (chargedG (recoveryWord n) τ).card=1 ∧
      Function.Injective (history σ head (wordPolicy (recoveryWord n)) τ))

end Trajectory
end
end Nightfall.GSP.Manuscript
