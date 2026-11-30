import AnchoredGeometry
import Model

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave4
open Nightfall.TensorCharacterV12.Wave6 (Primitive)
open Nightfall.TensorCharacterV12.FiberCount (varying)
open Nightfall.StructuralInformation.TensorMinimalZeroCircuit
open Nightfall.TensorCharacterV12.SourceGeometry
set_option maxHeartbeats 20000000
noncomputable section

/-- Flatten the recursive coordinate model to site-indexed assignments. -/
def coordAssignment {K : Type*} : (n : ℕ) → Coord K n → Fin n → K
  | 0, _, j => Fin.elim0 j
  | n+1, x, j => Fin.lastCases x.2 (coordAssignment n x.1) j

def assignmentCoord {K : Type*} : (n : ℕ) → (Fin n → K) → Coord K n
  | 0, _ => PUnit.unit
  | n+1, x => (assignmentCoord n (fun j => x j.castSucc),x (Fin.last n))

theorem coordAssignment_surj {K : Type*} (n : ℕ) :
    Function.Surjective (@coordAssignment K n) := by
  induction n with
  | zero =>
    intro x
    exact ⟨PUnit.unit,funext (fun j => Fin.elim0 j)⟩
  | succ n ih =>
    intro x
    obtain ⟨y,hy⟩ := ih (fun j => x j.castSucc)
    refine ⟨(y,x (Fin.last n)),?_⟩
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [coordAssignment]
    · simp [coordAssignment,hy]

theorem prefix_as_assignment {I K : Type*} (f : I → ℕ → K → F2)
    (n : ℕ) (i : I) (x : Coord K n) :
    prefixTensor f n i x =
      ∏ j : Fin n,f i j.val (coordAssignment n x j) := by
  induction n with
  | zero => simp [prefixTensor]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change prefixTensor f n i x.1*f i n x.2 = _
    rw [ih x.1]
    simp [coordAssignment]

theorem primitive_independent {I X : Type*} [Fintype I] [DecidableEq I]
    (p : I → X → F2) (B : Finset I) (hp : Primitive p B) :
    LinearIndependent F2 (fun i : B => p i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  let S : Finset B := univ.filter (fun i => c i≠0)
  let e : B ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have hS : (S.map e).Nonempty := ⟨e j,Finset.mem_map.mpr ⟨j,by simp [S,hj],rfl⟩⟩
  have hsub : S.map e⊆B := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hi
    exact b.property
  have hzero : (∑ i ∈ S.map e,p i)=0 := by
    rw [Finset.sum_map]
    funext x
    have h := congrFun hc x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
    rw [← h,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : c b=0
    · simp [S,hb]
    · have hone : c b=1 := by
        rcases Nightfall.TensorCharacterV21.binary_cases (c b) with hz | ho
        · exact False.elim (hb hz)
        · exact ho
      simp [S,hb,hone,e]
  exact hp (S.map e) hsub hS hzero

section Anchor
variable {I J K : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K]

/-- A reference part with constant factors outside F stays linearly
independent after restriction to F. -/
theorem anchored_independent (f : I → J → K → F2) (B : Finset I)
    (hB : B.Nonempty) (hprim : Primitive (tensorOn f univ) B) :
    LinearIndependent F2 (fun i : B => tensorOn f (varying f B) i.val) := by
  classical
  obtain ⟨b,hb⟩ := hB
  let F := varying f B
  have hfull := primitive_independent (tensorOn f univ) B hprim
  rw [Fintype.linearIndependent_iff] at hfull ⊢
  intro c hc j
  apply hfull c _ j
  funext x
  have h := congrFun hc x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
  have he (i : B) : tensorOn f univ i.val x =
      tensorOn f F i.val x*(∏ k ∈ univ \ F,f b k (x k)) := by
    unfold tensorOn
    have ht : (∏ k ∈ univ \ F,f i.val k (x k)) =
        ∏ k ∈ univ \ F,f b k (x k) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hf : f i.val k = f b k := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hk).2 ((Nightfall.TensorCharacterV21.mem_varying_iff f B k).mpr
          ⟨i.val,i.property,b,hb,hn⟩)
      rw [hf]
    rw [← ht,mul_comm]
    exact (Finset.prod_sdiff (s₁ := F) (s₂ := univ)
      (f := fun k => f i.val k (x k)) (Finset.subset_univ F)).symm
  calc
    _ = (∑ i : B, c i*tensorOn f F i.val x)*(∏ k ∈ univ \ F,f b k (x k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      ring
    _ = 0 := by rw [h,zero_mul]

theorem anchored_circuit_free_sites (f : I → J → K → F2)
    (hb : ∀ i j,f i j≠0) (hcon : Connected (tensorOn f univ))
    (hI : 1<Fintype.card I)
    (B : Finset I) (hB : B.Nonempty) (hprim : Primitive (tensorOn f univ) B) :
    (varying f (univ : Finset I) \ varying f B).card+B.card+1≤Fintype.card I := by
  classical
  have hli := anchored_independent f B hB hprim
  have hspan : Submodule.span F2 (Set.range (fun i : B => tensorOn f (varying f B) i.val)) ≤
      Submodule.span F2 (Set.range (tensorOn f (varying f B))) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  have hlow : B.card≤rowRank (tensorOn f (varying f B)) := by
    have h := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli,Fintype.card_coe] at h
    exact h
  have hgain := tensorOn_rank_gain f hb hcon (varying f B)
  have hhigh := connected_rank_strict (tensorOn f univ) hcon hI
  omega

end Anchor

/-- Free-site bound for an actual minimal circuit in the recursive model.
The reference part is any nonempty proper subset of the circuit. -/
theorem actual_anchored_circuit_sites {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (f : I → ℕ → K → F2)
    (L : ℕ) (hb : ∀ i j,f i j≠0)
    (E B : Finset I) (hE : IsMinimalZeroCircuit (prefixTensor f L) E)
    (hB : B.Nonempty) (hBE : B ⊂ E) :
    ((varying (fun i (j : Fin L) => f i j.val) E) \
      varying (fun i (j : Fin L) => f i j.val) B).card+B.card+1≤E.card := by
  classical
  let a : E → Fin L → K → F2 := fun i j => f i.val j.val
  let D : Finset E := univ.filter (fun i => i.val∈B)
  let emb : E ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have hDmap : D.map emb=B := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hBE.le hi⟩,by simp [D,hi],rfl⟩
  have hDcard : D.card=B.card := by rw [← hDmap,Finset.card_map]
  have hfull (i : E) (x : Coord K L) :
      tensorOn a univ i (coordAssignment L x)=prefixTensor f L i.val x := by
    rw [prefix_as_assignment]
    rfl
  have hz : (∑ i : E,tensorOn a univ i)=0 := by
    funext x
    obtain ⟨y,rfl⟩ := coordAssignment_surj L x
    simp only [Finset.sum_apply,Pi.zero_apply,hfull]
    have hh : (∑ i : E, prefixTensor f L i.val) = 0 := by
      rw [Finset.sum_coe_sort]
      exact hE.2.1
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun hh y
  have hproper (S : Finset E) (hS : S.Nonempty) (hS' : S≠univ) :
      (∑ i ∈ S,tensorOn a univ i)≠0 := by
    intro he
    have hsub : S.map emb⊂E := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro i hi
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
        exact j.property
      · intro heq
        apply hS'
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        have hc := congrArg Finset.card heq
        rw [Finset.card_map] at hc
        simpa [Fintype.card_coe,hc]
    apply hE.2.2 _ hsub (Finset.Nonempty.map hS)
    rw [Finset.sum_map]
    funext x
    have h := congrFun he (coordAssignment L x)
    simpa [Finset.sum_apply,Pi.zero_apply,hfull,emb] using h
  have hcon := minimal_relation_connected (tensorOn a univ) hz hproper
  have hD : D.Nonempty := Finset.card_pos.mp (by rw [hDcard]; exact Finset.card_pos.mpr hB)
  have hDproper : D≠univ := by
    intro he
    have h := Finset.card_lt_card hBE
    rw [he,Finset.card_univ,Fintype.card_coe] at hDcard
    omega
  have hprim : Primitive (tensorOn a univ) D := by
    intro S hSD hS
    apply hproper S hS
    intro he
    rw [he] at hSD
    exact hDproper (Finset.Subset.antisymm (Finset.subset_univ D) hSD)
  have hEcard : 1<Fintype.card E := by
    rw [Fintype.card_coe]
    have h := Finset.card_lt_card hBE
    have := Finset.card_pos.mpr hB
    omega
  have h := anchored_circuit_free_sites a (fun i j => hb i.val j.val) hcon hEcard D hD hprim
  have hV : varying a (univ : Finset E)=varying (fun i (j:Fin L) => f i j.val) E := by
    ext j
    simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and,a]
    constructor
    · rintro ⟨i,k,hne⟩
      exact ⟨i.val,i.property,k.val,k.property,hne⟩
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨⟨i,hi⟩,⟨k,hk⟩,hne⟩
  have hF : varying a D=varying (fun i (j:Fin L) => f i j.val) B := by
    ext j
    simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and,a,D]
    constructor
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨i.val,hi,k.val,hk,hne⟩
    · rintro ⟨i,hi,k,hk,hne⟩
      exact ⟨⟨i,hBE.le hi⟩,hi,⟨k,hBE.le hk⟩,hk,hne⟩
  rwa [hV,hF,hDcard,Fintype.card_coe] at h

end
end Nightfall.TC21
#print axioms Nightfall.TC21.actual_anchored_circuit_sites
