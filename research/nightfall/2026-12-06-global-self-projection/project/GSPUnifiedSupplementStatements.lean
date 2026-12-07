import GSPIsolationWitness
import GSPInformationLedger
import GSPClassicalProductInit

noncomputable section
open scoped BigOperators
namespace Nightfall.GSP.Isolation
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
def Frozen_pathSpan_complete : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)],
    ∀ i,pathSpan C M (∑ j,Module.finrank K (X j)) i=leastRows C M i

def Frozen_path_witness : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)]
    (t : ℕ) (j : I) (f : X j→ₗ[K] K)
    (hf : f∈pathSet C M t j),
    ∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
      ∃ w : List (Sum A I),w.length≤2*t ∧
        f.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w)

def Frozen_strong_basis_isolation : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [∀ i,FiniteDimensional K (X i)]
    [Fintype K] [DecidableEq K] [∀ i,Fintype (X i)]
    (j : I),
    ∃ b : Module.Basis (Fin (Module.finrank K (leastRows C M j))) K (leastRows C M j),
      ∀ k,∃ (i : I) (g : X i→ₗ[K] K),g∈C i ∧
        ∃ w : List (Sum A I),w.length≤2*(∑ l,Module.finrank K (X l)) ∧
          (b k).val.comp (readBlock j)=(g.comp (readBlock i)).comp (word M w)

end Nightfall.GSP.Isolation
namespace Nightfall.GSP.Information
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation
def Frozen_nested_label_ledger : Prop :=
  ∀ {S : Type} [Fintype S] {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (p : S→ℝ) (hp : ∀ s,0≤p s)
    (label : (j : ℕ)→S→Z j)
    (f : (j : ℕ)→Z (j+1)→Z j)
    (hf : ∀ j s,f j (label (j+1) s)=label j s)
    (m : ℕ),
    ledgerConditionalEntropy p (label m) (label 0)=
      ∑ j∈Finset.range m,ledgerConditionalEntropy p (label (j+1)) (label j)

def Frozen_independent_nested_labels : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {X T Z : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)] [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1)
    (t : (i : I)→X i→T i) (z : (i : I)→X i→Z i)
    (f : (i : I)→T i→Z i) (hf : ∀ i x,f i (t i x)=z i x),
    ledgerConditionalEntropy (prodMass p) (fun x : Plant X=>fun i=>t i (x i))
        (fun x : Plant X=>fun i=>z i (x i)) =
      ∑ i,ledgerConditionalEntropy (p i) (t i) (z i)

def Frozen_active_information_ledger : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [Fintype (predictRows C M→ₗ[K] K)] [DecidableEq (predictRows C M→ₗ[K] K)] [∀ i,Fintype (localRows C M i→ₗ[K] K)] [∀ i,DecidableEq (localRows C M i→ₗ[K] K)] [∀ i,Fintype (leastRows C M i→ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i→ₗ[K] K)]
    (off : A→Plant X) (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1),
    let P := prodMass p
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=
      ∑ i,ledgerConditionalEntropy (p i) (rowEvalMap (leastRows C M i)) (rowEvalMap (localRows C M i)) ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+
        ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)

def Frozen_active_uniform_ledger : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) [Fintype (predictRows C M→ₗ[K] K)] [DecidableEq (predictRows C M→ₗ[K] K)] [∀ i,Fintype (localRows C M i→ₗ[K] K)] [∀ i,DecidableEq (localRows C M i→ₗ[K] K)] [∀ i,Fintype (leastRows C M i→ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i→ₗ[K] K)]
    [Fintype K] (off : A→Plant X),
    let P := uniform (Plant X)
    let Γ := (∑ i,((Module.finrank K (leastRows C M i):ℝ)-
      Module.finrank K (localRows C M i)))*Real.log (Fintype.card K)
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=Γ ∧
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+Γ

end Nightfall.GSP.Information
end

namespace Nightfall.GSP.Predictive
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
open scoped BigOperators
noncomputable section
def Frozen_controlled_classical_product_initialization : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)] [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)] [∀ i,Fintype (X i)] {A : Type} (C : DualTuple K X) (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X)
    (D : Designated C M) (i : I)
    {R B O L : Type} [Fintype R] [Fintype B] [Fintype O] [Fintype L] [DecidableEq L]
    (seed : R→ℝ) (hs : ∀ r,0 ≤ seed r) (hs1 : ∑ r,seed r=1)
    (other : B→ℝ) (hb : ∀ b,0≤other b) (hb1 : ∑ b,other b=1)
    (context : B→Plant X)
    (otherEnc : R→B→O→ℝ)
    (ho : ∀ r b o,0≤otherEnc r b o) (ho1 : ∀ r b,∑ o,otherEnc r b o=1)
    (localEnc : R→X i→L→ℝ)
    (he : ∀ r x l,0≤localEnc r x l) (he1 : ∀ r x,∑ l,localEnc r x l=1)
    (guess : R→Fin (Module.finrank K (predictRows C M))→O→L→K)
    (ε : ℝ) (hq : 2≤Fintype.card K) (hε : ε≤1-(Fintype.card K:ℝ)⁻¹)
    (herr : ∀ j,1-(∑ r,∑ x : X i,∑ b,∑ o,∑ l,
      if D.output C M off j (Function.update (context b) i x)=guess r j o l
      then seed r*uniform (X i) x*other b*otherEnc r b o*localEnc r x l else 0) ≤ ε),
    (Module.finrank K (localRows C M i):ℝ)*
      (Real.log (Fintype.card K)-fanoTerm (Fintype.card K) ε)≤Real.log (Fintype.card L)
end
end Nightfall.GSP.Predictive
