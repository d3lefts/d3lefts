import GSPAffineInformation

namespace Nightfall.GSP.Information
open Nightfall.GEv6 Nightfall.GSP.Linear Nightfall.GSP.Predictive Nightfall.GSP.AffineInformation
open scoped BigOperators
noncomputable section

/-- Conditional entropy of the actual finer label under the original
law, averaged over the coarser label's positive-mass fibers. -/
def ledgerConditionalEntropy {S U V : Type} [Fintype S] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (p : S→ℝ) (u : S→U) (v : S→V) : ℝ :=
  ∑ k,sliceMass v p k*entropy (sliceMass u (conditionalMass v p k))

theorem label_entropy_difference {S U V : Type} [Fintype S] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (p : S→ℝ) (hp : ∀ s,0≤p s)
    (u : S→U) (v : S→V) (f : U→V) (hf : ∀ s,f (u s)=v s) :
    ledgerConditionalEntropy p u v=entropy (sliceMass u p)-entropy (sliceMass v p) := by
  have he : f∘u=v := funext hf
  have h := conditional_label_entropy u f p hp
  rw [he] at h
  exact h

theorem label_entropy_chain {S T Z Y : Type} [Fintype S] [Fintype T] [Fintype Z] [Fintype Y]
    [DecidableEq T] [DecidableEq Z] [DecidableEq Y]
    (p : S→ℝ) (hp : ∀ s,0≤p s)
    (t : S→T) (z : S→Z) (y : S→Y) (f : T→Z) (g : Z→Y)
    (hf : ∀ s,f (t s)=z s) (hg : ∀ s,g (z s)=y s) :
    ledgerConditionalEntropy p t y =
      ledgerConditionalEntropy p z y+ledgerConditionalEntropy p t z := by
  rw [label_entropy_difference p hp t y (g∘f) (fun s=>by simp [hf,hg]),
    label_entropy_difference p hp z y g hg,label_entropy_difference p hp t z f hf]
  ring

/-- Interface expansion may change the label alphabet at every step.
The telescoping identity concerns the actual conditional laws, not
only a rank sequence or a stipulated entropy difference. -/
theorem nested_label_ledger {S : Type} [Fintype S] {Z : ℕ→Type}
    [∀ j,Fintype (Z j)] [∀ j,DecidableEq (Z j)]
    (p : S→ℝ) (hp : ∀ s,0≤p s)
    (label : (j : ℕ)→S→Z j)
    (f : (j : ℕ)→Z (j+1)→Z j)
    (hf : ∀ j s,f j (label (j+1) s)=label j s)
    (m : ℕ) :
    ledgerConditionalEntropy p (label m) (label 0)=
      ∑ j∈Finset.range m,ledgerConditionalEntropy p (label (j+1)) (label j) := by
  have hd : ∀ j,∃ down : Z j→Z 0,∀ s,down (label j s)=label 0 s := by
    intro j
    induction j with
    | zero => exact ⟨id,fun _=>rfl⟩
    | succ j ih =>
      obtain ⟨down,hdown⟩ := ih
      exact ⟨down∘f j,fun s=>by simp only [Function.comp_apply,hf,hdown]⟩
  induction m with
  | zero =>
    rw [label_entropy_difference p hp (label 0) (label 0) id (fun _=>rfl)]
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ,←ih]
    obtain ⟨down,hdown⟩ := hd m
    exact label_entropy_chain p hp (label (m+1)) (label m) (label 0) (f m) down (hf m) hdown

section Independent
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X T Z : I→Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  [∀ i,Fintype (T i)] [∀ i,DecidableEq (T i)]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]

/-- In the independent case the entropy difference between two
separate nested local labels is the sum of the actual local
conditional entropies, including zero-probability labels. -/
theorem independent_nested_labels (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1)
    (t : (i : I)→X i→T i) (z : (i : I)→X i→Z i)
    (f : (i : I)→T i→Z i) (hf : ∀ i x,f i (t i x)=z i x) :
    ledgerConditionalEntropy (prodMass p) (fun x : Plant X=>fun i=>t i (x i))
        (fun x : Plant X=>fun i=>z i (x i)) =
      ∑ i,ledgerConditionalEntropy (p i) (t i) (z i) := by
  have he := label_entropy_difference (prodMass p)
    (fun x : Plant X=>show 0≤prodMass p x from Finset.prod_nonneg (fun i _=>hp i (x i)))
    (fun x : Plant X=>fun i=>t i (x i)) (fun x : Plant X=>fun i=>z i (x i))
    (fun u : Plant T=>fun i=>f i (u i)) (fun x=>funext (fun i=>hf i (x i)))
  rw [he]
  rw [separate_label_law,separate_label_law]
  rw [entropy_product _ (fun i=>slice_nonneg _ _ (hp i))
      (fun i=>(slice_mass_total _ _).trans (hp1 i)),
      entropy_product _ (fun i=>slice_nonneg _ _ (hp i))
      (fun i=>(slice_mass_total _ _).trans (hp1 i)),←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (label_entropy_difference (p i) (hp i) (t i) (z i) (f i) (hf i)).symm

end Independent

section LinearLedger
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {X : I→Type} [∀ i,AddCommGroup (X i)] [∀ i,Module K (X i)]
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  [∀ i,FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
variable {A : Type} (C : DualTuple K X)
variable (M : A→(i j : I)→X j→ₗ[K] X i) (off : A→Plant X)
variable [Fintype (predictRows C M→ₗ[K] K)] [DecidableEq (predictRows C M→ₗ[K] K)]
variable [∀ i,Fintype (localRows C M i→ₗ[K] K)] [∀ i,DecidableEq (localRows C M i→ₗ[K] K)]
variable [∀ i,Fintype (leastRows C M i→ₗ[K] K)] [∀ i,DecidableEq (leastRows C M i→ₗ[K] K)]

def strongLabel (x : Plant X) := fun i=>rowEvalMap (leastRows C M i) (x i)
def weakLabel (x : Plant X) := fun i=>rowEvalMap (localRows C M i) (x i)
def centralLabel (x : Plant X) := rowEvalMap (predictRows C M) x

/-- The local restriction of an actual strong dual evaluation gives
its weak label, with no representative or extra information. -/
def strongToWeak (i : I) (z : leastRows C M i→ₗ[K] K) :
    localRows C M i→ₗ[K] K :=
  z.comp (Submodule.inclusion (localRows_le_strong C M i))

theorem strong_to_weak (i : I) (x : X i) :
    strongToWeak C M i (rowEvalMap (leastRows C M i) x)=rowEvalMap (localRows C M i) x := by
  ext g
  rfl

/-- Full nonuniform ledger on actual strong, weak, and centralized
labels for independent microscopic input laws. -/
theorem active_information_ledger (off : A→Plant X) (p : (i : I)→X i→ℝ)
    (hp : ∀ i x,0≤p i x) (hp1 : ∀ i,∑ x,p i x=1) :
    let P := prodMass p
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=
      ∑ i,ledgerConditionalEntropy (p i) (rowEvalMap (leastRows C M i)) (rowEvalMap (localRows C M i)) ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+
        ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M) := by
  classical
  dsimp only
  obtain ⟨g,hg⟩ := exists_central_factor C M off
  have hg' : ∀ x,g (weakLabel C M x)=centralLabel C M x := hg
  let f := fun z : (i : I)→(leastRows C M i→ₗ[K] K)=>fun i=>strongToWeak C M i (z i)
  have hf : ∀ x,f (strongLabel C M x)=weakLabel C M x := fun x=>funext (fun i=>strong_to_weak C M i (x i))
  have hp' : ∀ x,0≤prodMass p x := fun x=>Finset.prod_nonneg (fun i _=>hp i (x i))
  have h1 : ledgerConditionalEntropy (prodMass p) (weakLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) (prodMass p) := by
    rw [label_entropy_difference (prodMass p) hp' (weakLabel C M) (centralLabel C M) g hg']
    unfold weakLabel centralLabel
    rw [separate_label_law,entropy_product _ (fun i=>slice_nonneg _ _ (hp i))
      (fun i=>(slice_mass_total _ _).trans (hp1 i))]
    exact (predictive_nonuniform_wyner C M off p hp hp1).symm
  have h2 := independent_nested_labels p hp hp1
    (fun i=>rowEvalMap (leastRows C M i)) (fun i=>rowEvalMap (localRows C M i))
    (strongToWeak C M) (strong_to_weak C M)
  exact ⟨h1,h2,(label_entropy_chain (prodMass p) hp' (strongLabel C M) (weakLabel C M) (centralLabel C M) f g hf hg').trans (by rw [h1])⟩

theorem active_uniform_ledger [Fintype K] (off : A→Plant X) :
    let P := uniform (Plant X)
    let Γ := (∑ i,((Module.finrank K (leastRows C M i):ℝ)-
      Module.finrank K (localRows C M i)))*Real.log (Fintype.card K)
    ledgerConditionalEntropy P (strongLabel C M) (weakLabel C M)=Γ ∧
    ledgerConditionalEntropy P (weakLabel C M) (centralLabel C M)=conditionalWyner (centralLabel C M) P ∧
    ledgerConditionalEntropy P (strongLabel C M) (centralLabel C M)=
      conditionalWyner (centralLabel C M) P+Γ := by
  dsimp only
  have h := active_information_ledger C M off (fun i=>uniform (X i))
    (fun i=>uniform_nonnegative (X i)) (fun i=>uniform_total (X i))
  rw [uniform_product] at h
  have hΓ := h.2.1
  have he (i : I) : ledgerConditionalEntropy (uniform (X i)) (rowEvalMap (leastRows C M i))
        (rowEvalMap (localRows C M i)) =
      ((Module.finrank K (leastRows C M i):ℝ)-Module.finrank K (localRows C M i))*Real.log (Fintype.card K) := by
    rw [label_entropy_difference _ (uniform_nonnegative _) _ _ (strongToWeak C M i) (strong_to_weak C M i),
      uniform_row_entropy,uniform_row_entropy,sub_mul]
  simp_rw [he] at hΓ
  rw [←Finset.sum_mul] at hΓ
  exact ⟨hΓ,h.1,h.2.2.trans (by rw [hΓ])⟩

end LinearLedger

end
end Nightfall.GSP.Information
