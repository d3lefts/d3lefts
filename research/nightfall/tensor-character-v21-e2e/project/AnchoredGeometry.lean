import ActualFiber

/-! Reference-anchored circuit locality, using arbitrary subsets of tensor
sites rather than a costly explicit permutation of the recursive tensor
coordinate type. This supplies the free-site inequality needed in Lemma 9. -/
namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave4
open Nightfall.TensorCharacterV12.Wave6 (Primitive)
open Nightfall.TensorCharacterV12.FiberCount (varying)
open Nightfall.TensorCharacterV12.SourceGeometry
set_option maxHeartbeats 20000000
noncomputable section

section Rank
variable {I J K : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K]

def tensorOn (f : I → J → K → F2) (S : Finset J) : I → (J → K) → F2 :=
  fun i x => ∏ j ∈ S,f i j (x j)

def pullback {P Q : Type*} (a : Q → P) : (P → F2) →ₗ[F2] (Q → F2) where
  toFun p := p ∘ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowRank_map_le {P Q : Type*} [Fintype P] [Fintype Q]
    (p : I → P → F2) (T : (P → F2) →ₗ[F2] (Q → F2)) :
    rowRank (fun i => T (p i)) ≤ rowRank p := by
  unfold rowRank
  have he : Set.range (fun i => T (p i)) = T '' Set.range p := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [he,← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

theorem tensorOn_insert_eval (f : I → J → K → F2) (S : Finset J)
    (j : J) (hj : j ∉ S) (i : I) (x : J → K) :
    tensorOn f (insert j S) i x =
      tensorOn f S i x * f i j (x j) := by
  simp [tensorOn,Finset.prod_insert hj,mul_comm]

theorem tensorOn_update (f : I → J → K → F2) (S : Finset J)
    (j : J) (hj : j ∉ S) (i : I) (x : J → K) (y : K) :
    tensorOn f S i (Function.update x j y) = tensorOn f S i x := by
  unfold tensorOn
  apply Finset.prod_congr rfl
  intro k hk
  simp [Function.update_of_ne (show k≠j by intro h; subst k; exact hj hk)]

theorem tensorOn_insert_rank (f : I → J → K → F2) (S : Finset J)
    (j : J) (hj : j ∉ S) :
    rowRank (tensorOn f (insert j S)) =
      rowRank (tens (tensorOn f S) (fun i => f i j)) := by
  classical
  have h1 : tensorOn f (insert j S) =
      fun i => pullback (fun x : J → K => (x,x j))
        (tens (tensorOn f S) (fun i => f i j) i) := by
    funext i x
    exact tensorOn_insert_eval f S j hj i x
  have h2 : tens (tensorOn f S) (fun i => f i j) =
      fun i => pullback (fun x : (J → K) × K => Function.update x.1 j x.2)
        (tensorOn f (insert j S) i) := by
    funext i x
    change tensorOn f S i x.1*f i j x.2 =
      tensorOn f (insert j S) i (Function.update x.1 j x.2)
    rw [tensorOn_insert_eval f S j hj,tensorOn_update f S j hj]
    simp
  apply le_antisymm
  · conv_lhs => rw [h1]
    exact rowRank_map_le _ _
  · conv_lhs => rw [h2]
    exact rowRank_map_le _ _

theorem tensorOn_splits_insert (f : I → J → K → F2) (S : Finset J)
    (j : J) (hj : j ∉ S) (B : Finset I)
    (hs : Splits (tensorOn f S) B) : Splits (tensorOn f (insert j S)) B := by
  intro c hc x
  let d : I → F2 := fun i => c i*f i j (x j)
  have hd (y : J → K) : ∑ i,d i*tensorOn f S i y = 0 := by
    have h := hc (Function.update y j (x j))
    simp_rw [tensorOn_insert_eval f S j hj,tensorOn_update f S j hj,
      Function.update_self] at h
    simpa only [d,mul_assoc,mul_left_comm,mul_comm] using h
  have h := hs d hd x
  simp_rw [tensorOn_insert_eval f S j hj]
  simpa only [d,mul_assoc,mul_left_comm,mul_comm] using h

theorem tensorOn_splits_mono (f : I → J → K → F2) (S T : Finset J)
    (hST : S ⊆ T) (B : Finset I) (hs : Splits (tensorOn f S) B) :
    Splits (tensorOn f T) B := by
  classical
  have h (U : Finset J) : Splits (tensorOn f (S ∪ U)) B := by
    induction U using Finset.induction_on with
    | empty => simpa using hs
    | insert j U hj ih =>
      rw [Finset.union_insert]
      by_cases hm : j ∈ S ∪ U
      · simpa [Finset.insert_eq_of_mem hm] using ih
      · exact tensorOn_splits_insert f (S ∪ U) j hm B ih
  simpa [Finset.union_eq_right.mpr hST] using h T

theorem tensorOn_rank_strict (f : I → J → K → F2)
    (hb : ∀ i j,f i j≠0) (hcon : Connected (tensorOn f univ))
    (S : Finset J) (j : J) (hj : j∉S) (hv : j∈varying f (univ : Finset I)) :
    rowRank (tensorOn f S) < rowRank (tensorOn f (insert j S)) := by
  classical
  rw [tensorOn_insert_rank f S j hj]
  by_contra! h
  have hmono := tensor_rank_mono (tensorOn f S) (fun i => f i j) (fun i => hb i j)
  have heq := le_antisymm h hmono
  obtain ⟨a,_,b,_,hne⟩ := (Nightfall.TensorCharacterV21.mem_varying_iff f univ j).mp hv
  let B := (univ : Finset I).filter (fun i => f i j = f a j)
  have hB : B.Nonempty := ⟨a,by simp [B]⟩
  have hproper : B ≠ univ := by
    intro he
    have hm : b ∈ B := he.symm ▸ Finset.mem_univ b
    exact hne (Finset.mem_filter.mp hm).2.symm
  have hs := rank_equal_splits (tensorOn f S) (fun i => f i j)
    (fun i => hb i j) heq (f a j)
  exact hcon B hB hproper (tensorOn_splits_mono f S univ
    (Finset.subset_univ _) B hs)

/-- Every varying site outside an arbitrary anchored subset consumes one
additional rank. This is the site-order-free form of the reference argument. -/
theorem tensorOn_rank_gain (f : I → J → K → F2) (hb : ∀ i j,f i j≠0)
    (hcon : Connected (tensorOn f univ)) (S : Finset J) :
    rowRank (tensorOn f S)+(varying f (univ : Finset I) \ S).card ≤
      rowRank (tensorOn f univ) := by
  classical
  let V := varying f (univ : Finset I)
  have h (U : Finset J) (hdis : Disjoint U S) :
      rowRank (tensorOn f S)+(U ∩ V).card ≤ rowRank (tensorOn f (S ∪ U)) := by
    induction U using Finset.induction_on with
    | empty => simp
    | insert j U hj ih =>
      have hjS : j∉S := by
        intro hh
        exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self _ _) hh
      have hU : Disjoint U S := Finset.disjoint_left.mpr
        (fun i hi hs => Finset.disjoint_left.mp hdis (Finset.mem_insert_of_mem hi) hs)
      have hprev := ih hU
      have hjSU : j∉S ∪ U := by simp [hjS,hj]
      rw [Finset.union_insert]
      by_cases hv : j∈V
      · have hcard : ((insert j U) ∩ V).card = (U∩V).card+1 := by
          have he : (insert j U) ∩ V = insert j (U ∩ V) := by
            ext i
            simp only [Finset.mem_inter,Finset.mem_insert]
            constructor
            · rintro ⟨rfl|hi,hiv⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hi,hiv⟩
            · rintro (rfl|⟨hi,hiv⟩)
              · exact ⟨Or.inl rfl,hv⟩
              · exact ⟨Or.inr hi,hiv⟩
          rw [he,Finset.card_insert_of_notMem (by simp [hj])]
        rw [hcard]
        have hs := tensorOn_rank_strict f hb hcon (S ∪ U) j hjSU hv
        omega
      · have hcard : (insert j U) ∩ V = U ∩ V := by
          ext i
          simp only [Finset.mem_inter,Finset.mem_insert]
          constructor
          · rintro ⟨rfl|hi,hiv⟩
            · exact False.elim (hv hiv)
            · exact ⟨hi,hiv⟩
          · rintro ⟨hi,hiv⟩
            exact ⟨Or.inr hi,hiv⟩
        rw [hcard,tensorOn_insert_rank f (S ∪ U) j hjSU]
        exact hprev.trans (tensor_rank_mono _ _ (fun i => hb i j))
  have hh := h (univ \ S) (Finset.disjoint_left.mpr
    (fun i hi hs => (Finset.mem_sdiff.mp hi).2 hs))
  have h1 : S ∪ (univ \ S) = (univ : Finset J) := by ext i; simp <;> tauto
  have h2 : (univ \ S) ∩ V = V \ S := by ext i; simp; tauto
  rwa [h1,h2] at hh

end Rank
end
end Nightfall.TC21
#print axioms Nightfall.TC21.tensorOn_rank_gain
