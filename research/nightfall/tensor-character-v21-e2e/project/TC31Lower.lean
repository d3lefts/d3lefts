import TC31Fiber

/-! An explicit split-chain family: e0+e1 is the fixed target factor,
e0 is the continuing branch, e1 is the emitted branch. Evaluation on
the all-zero assignment and individual selected pivots is an identity
matrix, giving independence without rank induction. -/
namespace Nightfall.TC31
open Finset
open Nightfall.TC21
open Nightfall.TensorCharacterV12.Wave6 (Primitive)
open Nightfall.TensorCharacterV12.FiberCount
open Nightfall.TensorCharacterV21 (F2)
noncomputable section
set_option maxHeartbeats 30000000

variable {J K : Type*} [Fintype J] [LinearOrder J]
  [Fintype K] [DecidableEq K]

abbrev pureFactor (K : Type*) [Fintype K] := {a : K → F2 // a ≠ 0}

def e0 (k0 : K) : pureFactor K :=
  ⟨fun k => if k=k0 then 1 else 0, by
    intro h
    have hh := congrFun h k0
    simp at hh⟩

def e01 (k0 k1 : K) : pureFactor K :=
  ⟨fun k => if k=k0 ∨ k=k1 then 1 else 0, by
    intro h
    have hh := congrFun h k0
    simp at hh⟩

def pureEval (a : J → pureFactor K) (x : J → K) : F2 :=
  ∏ j, (a j).val (x j)

def splitRow (k0 k1 : K) (S : Finset J) (p : Option S) : J → pureFactor K :=
  fun j => match p with
  | none => if j∈S then e0 k0 else e01 k0 k1
  | some i => if j=i.val then e0 k1 else
      if j∈S ∧ (j < i.val) then e0 k0 else e01 k0 k1

def probe (k0 k1 : K) (S : Finset J) (p : Option S) : J → K :=
  fun j => match p with
  | none => k0
  | some i => if j=i.val then k1 else k0

theorem split_probe_diagonal (k0 k1 : K) (hne : k0≠k1) (S : Finset J)
    (p : Option S) : pureEval (splitRow k0 k1 S p) (probe k0 k1 S p)=1 := by
  unfold pureEval
  apply Finset.prod_eq_one
  intro j _
  cases p with
  | none => simp [splitRow,probe,e0,e01]; split_ifs <;> simp [e0,e01]
  | some i =>
    by_cases hj : j=i.val
    · simp [splitRow,probe,hj,e0,e01]
    · simp only [splitRow,probe,if_neg hj]
      split_ifs <;> simp [e0,e01]

theorem split_probe_off (k0 k1 : K) (hne : k0≠k1) (S : Finset J)
    (p q : Option S) (hpq : p≠q) :
    pureEval (splitRow k0 k1 S p) (probe k0 k1 S q)=0 := by
  unfold pureEval
  cases p with
  | none =>
    cases q with
    | none => exact False.elim (hpq rfl)
    | some j =>
      apply Finset.prod_eq_zero (Finset.mem_univ j.val)
      simp [splitRow,probe,j.property,e0,Ne.symm hne]
  | some i =>
    cases q with
    | none =>
      apply Finset.prod_eq_zero (Finset.mem_univ i.val)
      simp [splitRow,probe,e0,hne]
    | some j =>
      have hij : i.val≠j.val := fun h => hpq (congrArg some (Subtype.ext h))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · apply Finset.prod_eq_zero (Finset.mem_univ i.val)
        simp [splitRow,probe,hij,e0,hne]
      · apply Finset.prod_eq_zero (Finset.mem_univ j.val)
        simp [splitRow,probe,Ne.symm hij,j.property,hgt,e0,Ne.symm hne]

def splitEmbedding (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    Option S ↪ (J → pureFactor K) :=
  ⟨splitRow k0 k1 S,by
    intro p q he
    by_contra hn
    have h1 := split_probe_diagonal k0 k1 hne S q
    have h0 := split_probe_off k0 k1 hne S p q hn
    rw [he,h1] at h0
    exact one_ne_zero h0⟩

def splitSupport (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    Finset (J → pureFactor K) :=
  univ.map (splitEmbedding k0 k1 hne S)

theorem splitSupport_card (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    (splitSupport k0 k1 hne S).card=S.card+1 := by
  simp [splitSupport,Fintype.card_option,Fintype.card_coe]

theorem splitSupport_primitive (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    Primitive (pureEval (J:=J) (K:=K)) (splitSupport k0 k1 hne S) := by
  classical
  intro C hC hn hz
  obtain ⟨a,ha⟩ := hn
  obtain ⟨p,_,hp⟩ := Finset.mem_map.mp (hC ha)
  let x := probe k0 k1 S p
  have hsum := congrFun hz x
  simp only [Finset.sum_apply,Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single a] at hsum
  · have he : pureEval a x=1 := by
      rw [← hp]
      exact split_probe_diagonal k0 k1 hne S p
    rw [he] at hsum
    exact one_ne_zero hsum
  · intro b hb hba
    obtain ⟨q,_,hq⟩ := Finset.mem_map.mp (hC hb)
    have hqp : q≠p := by
      intro he
      subst q
      exact hba (hq.symm.trans hp)
    rw [← hq]
    exact split_probe_off k0 k1 hne S q p hqp
  · exact fun h => False.elim (h ha)

theorem splitSupport_varying (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    varying (fun a : J → pureFactor K => a) (splitSupport k0 k1 hne S)=S := by
  classical
  ext j
  rw [Nightfall.TensorCharacterV21.mem_varying_iff]
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    by_contra hj
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hb
    have he (r : Option S) : splitRow k0 k1 S r j=e01 k0 k1 := by
      cases r with
      | none => simp [splitRow,hj]
      | some i =>
        have hji : j≠i.val := fun h => hj (h.symm ▸ i.property)
        simp [splitRow,hji,hj]
    exact hab ((he p).trans (he q).symm)
  · intro hj
    let p : Option S := some ⟨j,hj⟩
    refine ⟨splitRow k0 k1 S none,?_,splitRow k0 k1 S p,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨none,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
    · simp only [splitRow,hj,if_true,p]
      intro he
      have h := congrArg (fun a : pureFactor K => a.val k0) he
      simp [e0,hne] at h

/-- The unique active branch for a valid coordinate assignment is its
first selected k1 site, or none if no such site occurs. -/
theorem split_sum_valid (k0 k1 : K) (hne : k0≠k1) (S : Finset J)
    (x : J → K) (hx : ∀ j,x j=k0 ∨ x j=k1) :
    (∑ p : Option S,pureEval (splitRow k0 k1 S p) x)=1 := by
  classical
  let A := S.filter (fun j => x j=k1)
  by_cases hA : A.Nonempty
  · let i := A.min' hA
    have hiA : i∈A := Finset.min'_mem _ _
    have hiS := (Finset.mem_filter.mp hiA).1
    have hxi := (Finset.mem_filter.mp hiA).2
    let p : Option S := some ⟨i,hiS⟩
    rw [Finset.sum_eq_single p]
    · unfold pureEval
      apply Finset.prod_eq_one
      intro j _
      by_cases hji : j=i
      · simp [splitRow,p,hji,e0,hxi]
      · by_cases hj : j∈S ∧ (j < i)
        · have hxj : x j=k0 := by
            rcases hx j with h|h
            · exact h
            · have hm : j∈A := Finset.mem_filter.mpr ⟨hj.1,h⟩
              have hl := Finset.min'_le A j hm
              exact False.elim (not_le_of_gt hj.2 hl)
          simp [splitRow,p,hji,hj,e0,hxj]
        · simp [splitRow,p,hji,hj,e01,hx j]
    · intro q _ hq
      unfold pureEval
      cases q with
      | none =>
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [splitRow,hiS,e0,hxi,Ne.symm hne]
      | some j =>
        have hji : j.val≠i := fun h => hq (congrArg some (Subtype.ext h))
        rcases lt_or_gt_of_ne hji with hlt|hgt
        · have hxj : x j.val=k0 := by
            rcases hx j.val with h|h
            · exact h
            · have hm : j.val∈A := Finset.mem_filter.mpr ⟨j.property,h⟩
              exact False.elim (not_le_of_gt hlt (Finset.min'_le A _ hm))
          apply Finset.prod_eq_zero (Finset.mem_univ j.val)
          simp [splitRow,e0,hxj,hne]
        · apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [splitRow,Ne.symm hji,hiS,hgt,e0,hxi,Ne.symm hne]
    · simp
  · have hzero (j : J) (hj : j∈S) : x j=k0 := by
      rcases hx j with h|h
      · exact h
      · exact False.elim (hA ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩)
    rw [Finset.sum_eq_single none]
    · unfold pureEval
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j∈S
      · simp [splitRow,hj,e0,hzero j hj]
      · simp [splitRow,hj,e01,hx j]
    · intro q _ hq
      cases q with
      | none => exact False.elim (hq rfl)
      | some i =>
        unfold pureEval
        apply Finset.prod_eq_zero (Finset.mem_univ i.val)
        simp [splitRow,e0,hzero _ i.property,hne]
    · simp

theorem splitSupport_frequency (k0 k1 : K) (hne : k0≠k1) (S : Finset J) :
    (∑ a ∈ splitSupport k0 k1 hne S,pureEval a)=pureEval (fun _ : J => e01 k0 k1) := by
  classical
  unfold splitSupport
  rw [Finset.sum_map]
  funext x
  simp only [Finset.sum_apply]
  change (∑ p : Option S,pureEval (splitRow k0 k1 S p) x)=_
  by_cases hx : ∀ j,x j=k0 ∨ x j=k1
  · rw [split_sum_valid k0 k1 hne S x hx]
    simp [pureEval,e01,hx]
  · push_neg at hx
    obtain ⟨j,hj0,hj1⟩ := hx
    have htarget : pureEval (fun _ : J => e01 k0 k1) x=0 := by
      unfold pureEval
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [e01,hj0,hj1]
    rw [htarget]
    apply Finset.sum_eq_zero
    intro p _
    unfold pureEval
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases p with
    | none => by_cases h : j∈S <;> simp [splitRow,h,e0,e01,hj0,hj1]
    | some i =>
      by_cases h : j=i.val
      · have hi : x i.val ≠ k1 := by simpa only [← h] using hj1
        simp [splitRow,h,e0,hi]
      · by_cases h' : j∈S ∧ (j < i.val) <;> simp [splitRow,h,h',e0,e01,hj0,hj1]

theorem full_pure_fiber_lower (k0 k1 : K) (hne : k0≠k1) (d : ℕ)
    (hd : 1≤d) :
    (Fintype.card J).choose (d-1) ≤
      (primitiveFiber (pureEval (J:=J) (K:=K)) d
        (pureEval (fun _ : J => e01 k0 k1))).card := by
  classical
  rw [← Finset.card_univ,← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (f := splitSupport k0 k1 hne)
  · intro S hS
    have hcard : (splitSupport k0 k1 hne S).card ≤ d := by
      rw [splitSupport_card,(Finset.mem_powersetCard.mp hS).2]
      omega
    have hm : splitSupport k0 k1 hne S ∈ (univ : Finset (Finset (J → pureFactor K))).filter
        (fun U => Primitive (pureEval (J:=J) (K:=K)) U ∧ U.card ≤ d ∧
          (∑ i ∈ U, pureEval (J:=J) (K:=K) i) = pureEval (fun _ : J => e01 k0 k1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        splitSupport_primitive k0 k1 hne S,hcard,
        splitSupport_frequency k0 k1 hne S⟩
    rw [Finset.mem_coe]
    unfold primitiveFiber
    convert hm
  · intro S _ T _ he
    have hh := congrArg (varying (fun a : J → pureFactor K => a)) he
    rwa [splitSupport_varying,splitSupport_varying] at hh

/-- Relate the explicit full-row model to the very same recursive tensor
coordinates used by the upper bound. No change of source or query index. -/
def fullFactors (L : ℕ) (k0 : K)
    (a : Fin L → pureFactor K) (j : ℕ) : K → F2 :=
  if h : j<L then (a ⟨j,h⟩).val else (e0 k0).val

theorem fullFactors_nonzero (L : ℕ) (k0 : K)
    (a : Fin L → pureFactor K) (j : ℕ) :
    fullFactors L k0 a j≠0 := by
  unfold fullFactors
  split_ifs with h
  · exact (a ⟨j,h⟩).property
  · exact (e0 k0).property

theorem full_prefix_eval (L : ℕ) (k0 : K)
    (a : Fin L → pureFactor K) (x : Nightfall.TensorCharacterV12.Wave4.Coord K L) :
    Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L a x =
      pureEval a (coordAssignment L x) := by
  rw [prefix_as_assignment]
  unfold pureEval
  apply Finset.prod_congr rfl
  intro j _
  simp [fullFactors,j.isLt]

theorem full_prefix_injective (L : ℕ) (k0 : K) :
    Function.Injective (Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L) := by
  intro a b h
  funext j
  apply Subtype.ext
  have h' := (Nightfall.TensorCharacterV12.SourceGeometry.prefix_tensor_unique
    (fullFactors L k0) (fullFactors_nonzero L k0) a b L).mp h j.val j.isLt
  simpa [fullFactors,j.isLt] using h'

theorem full_fiber_model (L : ℕ) (k0 k1 : K) (d : ℕ) :
    primitiveFiber (pureEval (J:=Fin L) (K:=K)) d (pureEval (fun _ : Fin L => e01 k0 k1)) =
    primitiveFiber (Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L) d
      (Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L
        (fun _ : Fin L => e01 k0 k1)) := by
  classical
  let g := Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L
  let a0 : Fin L → pureFactor K := fun _ => e01 k0 k1
  have hsum (C : Finset (Fin L → pureFactor K))
      (z : (Fin L → K) → F2) (z' : Nightfall.TensorCharacterV12.Wave4.Coord K L → F2)
      (hz : ∀ x,z' x=z (coordAssignment L x)) :
      (∑ a ∈ C,pureEval a)=z ↔ (∑ a ∈ C,g a)=z' := by
    constructor
    · intro h
      funext x
      rw [hz x]
      have hx := congrFun h (coordAssignment L x)
      simp only [Finset.sum_apply] at hx ⊢
      simpa only [g,full_prefix_eval] using hx
    · intro h
      funext y
      obtain ⟨x,rfl⟩ := coordAssignment_surj L y
      have hx := congrFun h x
      simp only [Finset.sum_apply] at hx ⊢
      rw [hz x] at hx
      simpa only [g,full_prefix_eval] using hx
  have hprim (C : Finset (Fin L → pureFactor K)) :
      Primitive (pureEval (J:=Fin L) (K:=K)) C ↔ Primitive g C := by
    constructor
    · intro h T hT hn hz
      exact h T hT hn ((hsum T 0 0 (fun _ => rfl)).mpr hz)
    · intro h T hT hn hz
      exact h T hT hn ((hsum T 0 0 (fun _ => rfl)).mp hz)
  ext C
  simp only [primitiveFiber,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hprim,hsum C (pureEval a0) (g a0) (full_prefix_eval L k0 a0)]

theorem actual_full_fiber_lower (L : ℕ) (k0 k1 : K) (hne : k0≠k1) (d : ℕ)
    (hd : 1≤d) :
    L.choose (d-1) ≤
      (primitiveFiber (Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L)
        d (Nightfall.TensorCharacterV12.Wave4.prefixTensor (fullFactors L k0) L
          (fun _ : Fin L => e01 k0 k1))).card := by
  have h := full_pure_fiber_lower (J:=Fin L) k0 k1 hne d hd
  rw [Fintype.card_fin,full_fiber_model L k0 k1 d] at h
  exact h

end
end Nightfall.TC31
#print axioms Nightfall.TC31.full_pure_fiber_lower

#print axioms Nightfall.TC31.actual_full_fiber_lower
