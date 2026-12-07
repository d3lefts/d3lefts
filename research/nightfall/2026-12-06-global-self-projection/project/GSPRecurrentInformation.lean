import GSPManuscriptExampleEndpoints
import GSPFano

namespace Nightfall.GSP.Examples
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation Nightfall.GSP.Fano
open scoped BigOperators
noncomputable section
variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- The actual two-record label of a center and a nonempty group
of other contributing nodes. Inactive coordinates are not observed. -/
def sumRecord (c : I) (S : Finset I) : (I→V)→ₗ[K] (V×V) where
  toFun x := (x c,∑ j∈S,x j)
  map_add' := by intros; ext <;> simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext <;> simp [Finset.smul_sum]

theorem sumRecord_surjective (c : I) (S : Finset I) (hc : c∉S) (hs : S.Nonempty) :
    Function.Surjective (sumRecord (K:=K) (V:=V) c S) := by
  intro y
  obtain ⟨j,hj⟩ := hs
  have hjc : j≠c := by intro h; subst j; exact hc hj
  refine ⟨fun i=>if i=c then y.1 else if i=j then y.2 else 0,?_⟩
  apply Prod.ext
  · simp [sumRecord]
  · change (∑ i∈S,if i=c then y.1 else if i=j then y.2 else 0)=y.2
    have he : ∀ i∈S,(if i=c then y.1 else if i=j then y.2 else 0)=
        (if i=j then y.2 else 0) := by
      intro i hi
      have hn : i≠c := by intro h; subst i; exact hc hi
      simp [hn]
    rw [Finset.sum_congr rfl he]
    simp [hj]

/-- Exact conditional Wyner value of the actual uniform independent
registers, including unused registers. This is a mixture-infimum
identity, not simply a comparison of the alphabet counts. -/
theorem sum_record_wyner (c : I) (S : Finset I) (hc : c∉S) (hs : S.Nonempty) :
    conditionalWyner (sumRecord (K:=K) (V:=V) c S) (uniform (I→V)) =
      ((S.card:ℝ)-1)*Real.log (Fintype.card V) := by
  classical
  let z : I→V→V := fun i x=>if i=c ∨ i∈S then x else 0
  let f := sumRecord (K:=K) (V:=V) c S
  have hy (x : I→V) : f (fun i=>z i (x i))=f x := by
    apply Prod.ext
    · simp [f,sumRecord,z]
    · change (∑ i∈S,z i (x i))=∑ i∈S,x i
      exact Finset.sum_congr rfl (fun i hi=>by simp [z,hi])
  have hmove : ∀ x x' : I→V,0<prodMass (fun _ : I=>uniform V) x →
      0<prodMass (fun _ : I=>uniform V) x' →
      f (fun i=>z i (x i))=f (fun i=>z i (x' i)) →
      (∃ i,∀ j,j≠i→x j=x' j) →
      (fun i=>z i (x i))=(fun i=>z i (x' i)) := by
    intro x x' _ _ he hm
    rw [hy,hy] at he
    obtain ⟨i,hi⟩ := hm
    funext j
    by_cases hj : j=i
    · subst j
      by_cases hic : i=c
      · subst i
        have h := congrArg Prod.fst he
        change x c=x' c at h
        rw [h]
      · by_cases his : i∈S
        · have h := congrArg Prod.snd he
          change (∑ j∈S,x j)=(∑ j∈S,x' j) at h
          rw [←Finset.sum_erase_add S x his,←Finset.sum_erase_add S x' his] at h
          have hs' : (∑ j∈S.erase i,x j)=∑ j∈S.erase i,x' j :=
            Finset.sum_congr rfl (fun j hj=>hi j (Finset.ne_of_mem_erase hj))
          rw [hs'] at h
          rw [add_left_cancel h]
        · simp [z,hic,his]
    · rw [hi j hj]
  have h := independent_label_identity (fun _ : I=>uniform V)
    (fun _=>uniform_nonnegative V) (fun _=>uniform_total V) z f hmove
  have he : (fun x : I→V=>f (fun i=>z i (x i)))=(f : (I→V)→V×V) := funext hy
  rw [he,uniform_product,uniform_linear_image f (sumRecord_surjective c S hc hs),
    uniform_entropy] at h
  have hlocal (i : I) : entropy (sliceMass (z i) (uniform V)) =
      if i=c ∨ i∈S then Real.log (Fintype.card V) else 0 := by
    by_cases hi : i=c ∨ i∈S
    · have hz : z i=(LinearMap.id : V→ₗ[K] V) := by funext x; simp [z,hi]
      rw [hz,uniform_linear_image _ Function.surjective_id,uniform_entropy,if_pos hi]
    · rw [if_neg hi]
      apply entropy_concentrated _ 0 (slice_nonneg _ _ (uniform_nonnegative V))
        ((slice_mass_total _ _).trans (uniform_total V))
      intro x hx
      unfold sliceMass
      simp [z,hi,Ne.symm hx]
  simp_rw [hlocal] at h
  have hsum : (∑ i : I,if i=c ∨ i∈S then Real.log (Fintype.card V) else 0)=
      ((S.card:ℝ)+1)*Real.log (Fintype.card V) := by
    rw [←Finset.sum_filter]
    have hset : (Finset.univ.filter (fun i=>i=c ∨ i∈S))=insert c S := by
      ext i; simp
    rw [hset,Finset.sum_const,Finset.card_insert_of_notMem hc,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [hsum,Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  change conditionalWyner f (uniform (I→V))=_ 
  rw [h]
  ring

/-- Uniform law is invariant under every finite permutation. -/
theorem uniform_invariant_of_bijective {T : Type} [Fintype T] [DecidableEq T]
    (step : T→T) (h : Function.Bijective step) :
    sliceMass step (uniform T)=uniform T := by
  classical
  let e := Equiv.ofBijective step h
  funext y
  unfold sliceMass
  have hy : ∀ x,step x=y ↔ x=e.symm y := by
    intro x
    change e x=y ↔ x=e.symm y
    exact e.apply_eq_iff_eq_symm_apply
  simp_rw [hy]
  simp [uniform]

/-- An exact simultaneous edge message for an injective dependency
must distinguish every possible sender value, even with arbitrary
nonlinear message and receiving functions. -/
theorem injective_edge_width {S W R : Type} [Fintype S] [Fintype W]
    (send : S→W) (recv : W→R) (target : S→R)
    (hi : Function.Injective target) (h : ∀ s,recv (send s)=target s) :
    Fintype.card S≤Fintype.card W := by
  apply Fintype.card_le_of_injective send
  intro u v he
  apply hi
  rw [←h,←h,he]

section Concrete
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Every register in the original star is one coordinate of the
product law; the actual central label is exactly the sum-record map. -/
def starPack (x : Option J→V) : StarState J V :=
  ⟨x none,fun j=>x (some j)⟩

theorem star_wyner_uniform (L : Type) [Field L] [Module L V] (j₀ : J) :
    conditionalWyner (fun x : Option J→V=>starLabel (starPack x))
      (uniform (Option J→V)) =
      ((Fintype.card J:ℝ)-1)*Real.log (Fintype.card V) := by
  classical
  let S : Finset (Option J) := Finset.univ.map ⟨some,Option.some_injective J⟩
  have h0 : none∉S := by simp [S]
  have hS : S.Nonempty := ⟨some j₀,by simp [S]⟩
  have h := sum_record_wyner (K:=L) (V:=V) none S h0 hS
  have he : (sumRecord (K:=L) (V:=V) none S : (Option J→V)→V×V)=
      fun x=>starLabel (starPack x) := by
    funext x
    apply Prod.ext
    · rfl
    · simp [sumRecord,S,starLabel,starPack,Finset.sum_map]
  rw [he] at h
  simpa [S] using h

/-- Three distinguished registers and the k hidden registers, with
the original cancellation label on the actual full Cartesian domain. -/
def cancelPack (x : Sum (Fin 3) J→V) : CancelState J V :=
  ⟨x (.inl 0),x (.inl 1),x (.inl 2),fun j=>x (.inr j)⟩

theorem cancel_wyner_uniform (L : Type) [Field L] [Module L V] :
    conditionalWyner (fun x : Sum (Fin 3) J→V=>cancelLabel (cancelPack x))
      (uniform (Sum (Fin 3) J→V)) = Real.log (Fintype.card V) := by
  classical
  let c : Sum (Fin 3) J := .inl 0
  let S : Finset (Sum (Fin 3) J) := {.inl 1,.inl 2}
  have h0 : c∉S := by simp [c,S]
  have hS : S.Nonempty := ⟨.inl 1,by simp [S]⟩
  have h := sum_record_wyner (K:=L) (V:=V) c S h0 hS
  have he : (sumRecord (K:=L) (V:=V) c S : (Sum (Fin 3) J→V)→V×V)=
      fun x=>cancelLabel (cancelPack x) := by
    funext x
    apply Prod.ext
    · rfl
    · simp [sumRecord,c,S,cancelLabel,cancelPack]
  rw [he] at h
  norm_num [S] at h
  exact h

end Concrete
end
end Nightfall.GSP.Examples
