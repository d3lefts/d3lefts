import AnchoredCircuit

namespace Nightfall.BinaryCharacterV1
open Finset
open scoped BigOperators
noncomputable section

variable {q L : ℕ}

/-- A concrete split of a nonzero local tensor factor into two basis
vectors. The split rows below are indicator functions of disjoint cells. -/
def firstAxis (hq : 2≤q) : Factor q :=
  ⟨fun j => if j.val=0 then 1 else 0, by
    intro h
    have he := congrFun h (⟨0,by omega⟩ : Fin q)
    simp at he⟩

def secondAxis (hq : 2≤q) : Factor q :=
  ⟨fun j => if j.val=1 then 1 else 0, by
    intro h
    have he := congrFun h (⟨1,by omega⟩ : Fin q)
    simp at he⟩

def combinedAxis (hq : 2≤q) : Factor q :=
  ⟨fun j => if j.val=0 ∨ j.val=1 then 1 else 0, by
    intro h
    have he := congrFun h (⟨0,by omega⟩ : Fin q)
    simp at he⟩

theorem axis_ne (hq : 2≤q) : firstAxis hq ≠ secondAxis hq := by
  intro h
  have he := congrFun (congrArg Subtype.val h) (⟨0,by omega⟩ : Fin q)
  simp [firstAxis,secondAxis] at he

theorem first_ne_combined (hq : 2≤q) : firstAxis hq ≠ combinedAxis hq := by
  intro h
  have he := congrFun (congrArg Subtype.val h) (⟨1,by omega⟩ : Fin q)
  simp [firstAxis,combinedAxis] at he

theorem second_ne_combined (hq : 2≤q) : secondAxis hq ≠ combinedAxis hq := by
  intro h
  have he := congrFun (congrArg Subtype.val h) (⟨0,by omega⟩ : Fin q)
  simp [secondAxis,combinedAxis] at he

def splitRow (hq : 2≤q) (S : Finset (Fin L)) (k : Option S) : PureRow q L :=
  fun j =>
    if j ∈ S then
      match k with
      | none => secondAxis hq
      | some i => if j=i.val then firstAxis hq
                  else if j<i.val then secondAxis hq else combinedAxis hq
    else combinedAxis hq

theorem splitRow_injective (hq : 2≤q) (S : Finset (Fin L)) :
    Function.Injective (splitRow hq S) := by
  intro k l h
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some i =>
      have he := congrFun h i.val
      simp [splitRow,i.property] at he
      exact False.elim (axis_ne hq he.symm)
  | some i =>
    cases l with
    | none =>
      have he := congrFun h i.val
      simp [splitRow,i.property] at he
      exact False.elim (axis_ne hq he)
    | some j =>
      have he := congrFun h i.val
      by_cases hij : i=j
      · simp [hij]
      · have hv : i.val≠j.val := fun h' => hij (Subtype.ext h')
        simp only [splitRow,i.property,if_true,hv,if_false] at he
        split at he
        · exact False.elim (axis_ne hq he)
        · exact False.elim (first_ne_combined hq he)

def splitSupports (hq : 2≤q) (S : Finset (Fin L)) : Finset (PureRow q L) :=
  univ.map ⟨splitRow hq S,splitRow_injective hq S⟩

theorem splitSupports_card (hq : 2≤q) (S : Finset (Fin L)) :
    (splitSupports hq S).card=S.card+1 := by
  simp [splitSupports, Nat.add_comm]

/-- The pure split row is nonzero exactly on its corresponding cell.
This is a product of zero/one-valued local factors over F2. -/
def inBaseCube (x : Fin L → Fin q) : Prop :=
  ∀ j,(x j).val=0 ∨ (x j).val=1

def inCell (S : Finset (Fin L)) (k : Option S) (x : Fin L → Fin q) : Prop :=
  inBaseCube x ∧
  match k with
  | none => ∀ j∈S,(x j).val=1
  | some i => (x i.val).val=0 ∧ ∀ j∈S,j<i.val→(x j).val=1

theorem binary_prod_eq_one {J : Type*} [DecidableEq J] (U : Finset J)
    (f : J → ZMod 2) :
    (∏ j∈U,f j)=1 ↔ ∀ j∈U,f j=1 := by
  constructor
  · intro h j hj
    rcases bit_cases (f j) with h0|h1
    · rw [Finset.prod_eq_zero hj h0] at h
      exact False.elim (zero_ne_one h)
    · exact h1
  · exact Finset.prod_eq_one

theorem splitRow_cell (hq : 2≤q) (S : Finset (Fin L)) (k : Option S)
    (x : Fin L → Fin q) :
    pureTensor (splitRow hq S k) x = if inCell S k x then 1 else 0 := by
  classical
  have he : pureTensor (splitRow hq S k) x=1 ↔ inCell S k x := by
    unfold pureTensor
    rw [binary_prod_eq_one]
    simp only [Finset.mem_univ,true_implies]
    cases k with
    | none =>
      simp only [inCell,inBaseCube,splitRow]
      constructor
      · intro h
        refine ⟨?_,?_⟩
        · intro j
          specialize h j
          by_cases hj : j∈S
          · simp [hj,secondAxis] at h
            exact Or.inr h
          · simpa [hj,combinedAxis] using h
        · intro j hj
          simpa [hj,secondAxis] using h j
      · rintro ⟨h,hS⟩ j
        by_cases hj : j∈S
        · simp [hj,secondAxis,hS j hj]
        · simp [hj,combinedAxis,h j]
    | some i =>
      simp only [inCell,inBaseCube,splitRow]
      constructor
      · intro h
        refine ⟨?_,?_,?_⟩
        · intro j
          specialize h j
          by_cases hj : j∈S
          · by_cases hji : j=i.val
            · simp [hj,hji,firstAxis] at h
              exact Or.inl h
            · by_cases hlt : j<i.val
              · simp [hj,hji,hlt,secondAxis] at h
                exact Or.inr h
              · simpa [hj,hji,hlt,combinedAxis] using h
          · simpa [hj,combinedAxis] using h
        · simpa [i.property,firstAxis] using h i.val
        · intro j hj hlt
          simpa [hj,ne_of_lt hlt,hlt,secondAxis] using h j
      · rintro ⟨h,h0,h1⟩ j
        by_cases hj : j∈S
        · by_cases he : j=i.val
          · subst j; simp [i.property,firstAxis,h0]
          · by_cases hlt : j<i.val
            · simp [hj,he,hlt,secondAxis,h1 j hj hlt]
            · simp [hj,he,hlt,combinedAxis,h j]
        · simp [hj,combinedAxis,h j]
  by_cases h : inCell S k x
  · simp [h,he.mpr h]
  · have hz := (bit_cases (pureTensor (splitRow hq S k) x)).resolve_right (fun h' => h (he.mp h'))
    simp [h,hz]

theorem unique_cell (S : Finset (Fin L)) (x : Fin L → Fin q) (hx : inBaseCube x) :
    ∃! k : Option S,inCell S k x := by
  classical
  let U := S.filter (fun j => (x j).val=0)
  by_cases hu : U.Nonempty
  · let i := U.min' hu
    have hiU : i∈U := Finset.min'_mem U hu
    have hi : i∈S := (Finset.mem_filter.mp hiU).1
    have h0 : (x i).val=0 := (Finset.mem_filter.mp hiU).2
    have h1 : ∀ j∈S,j<i→(x j).val=1 := by
      intro j hj hjlt
      rcases hx j with hj0|hj1
      · have hjU : j∈U := Finset.mem_filter.mpr ⟨hj,hj0⟩
        exact False.elim ((not_le_of_gt hjlt) (Finset.min'_le U j hjU))
      · exact hj1
    refine ⟨some ⟨i,hi⟩,⟨hx,h0,h1⟩,?_⟩
    intro k hk
    cases k with
    | none =>
      exact False.elim (by have h := hk.2 i hi; omega)
    | some j =>
      have hjU : j.val∈U := Finset.mem_filter.mpr ⟨j.property,hk.2.1⟩
      have hle := Finset.min'_le U j.val hjU
      have hge : j.val≤i := by
        by_contra! hlt
        have hh := hk.2.2 i hi hlt
        omega
      have he : j.val=i := le_antisymm hge hle
      exact congrArg some (Subtype.ext he)
  · refine ⟨none,⟨hx,?_⟩,?_⟩
    · intro j hj
      rcases hx j with h|h
      · exact False.elim (hu ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩)
      · exact h
    · intro k hk
      cases k with
      | none => rfl
      | some j => exact False.elim (hu ⟨j.val,Finset.mem_filter.mpr ⟨j.property,hk.2.1⟩⟩)

/-- Each cell has an explicit point, so its indicator is independent
of all the other cell indicators. -/
-- Use an explicitly total formulation instead of a dependent conjunction
-- for the witness point (the proof of membership is introduced by the if).
def witnessPoint (hq : 2≤q) (S : Finset (Fin L)) (k : Option S) : Fin L → Fin q :=
  fun j => if hj : j∈S then
    if k=some ⟨j,hj⟩ then ⟨0,by omega⟩ else ⟨1,by omega⟩
  else ⟨0,by omega⟩

theorem witness_inCell (hq : 2≤q) (S : Finset (Fin L)) (k : Option S) :
    inCell S k (witnessPoint hq S k) := by
  classical
  have hb : inBaseCube (witnessPoint hq S k) := by
    intro j
    unfold witnessPoint
    split <;> split <;> simp
  refine ⟨hb,?_⟩
  cases k with
  | none =>
    intro j hj
    simp [witnessPoint,hj]
  | some i =>
    refine ⟨by simp [witnessPoint,i.property],?_⟩
    intro j hj hlt
    have hne : i≠⟨j,hj⟩ := by
      intro h
      have he := congrArg Subtype.val h
      exact (ne_of_lt hlt) he.symm
    simp [witnessPoint,hj,hne]

theorem splitRows_independent (hq : 2≤q) (S : Finset (Fin L)) :
    LinearIndependent (ZMod 2) (fun k : Option S => pureTensor (splitRow hq S k)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  let x := witnessPoint hq S k
  have hk : inCell S k x := witness_inCell hq S k
  have hunique (l : Option S) (hl : inCell S l x) : l=k := by
    obtain ⟨m,hm,huniq⟩ := unique_cell S x hk.1
    exact (huniq l hl).trans (huniq k hk).symm
  have h := congrFun hc x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [Finset.sum_eq_single k] at h
  · simpa [splitRow_cell, hk] using h
  · intro l _ hl
    simp [splitRow_cell,show ¬inCell S l x from fun h => hl (hunique l h)]
  · simp

theorem splitRows_sum (hq : 2≤q) (S : Finset (Fin L)) :
    (∑ k : Option S,pureTensor (splitRow hq S k)) =
      pureTensor (fun _ => combinedAxis hq) := by
  classical
  funext x
  simp only [Finset.sum_apply]
  simp_rw [splitRow_cell]
  have hbase : pureTensor (fun _ : Fin L => combinedAxis hq) x=1 ↔ inBaseCube x := by
    unfold pureTensor inBaseCube
    rw [binary_prod_eq_one]
    simp [combinedAxis]
  by_cases hx : inBaseCube x
  · obtain ⟨k,hk,huniq⟩ := unique_cell S x hx
    rw [hbase.mpr hx,Finset.sum_eq_single k]
    · simp [hk]
    · intro l _ hl; simp [show ¬inCell S l x from fun h => hl (huniq l h)]
    · simp
  · have hz := (bit_cases (pureTensor (fun _ : Fin L => combinedAxis hq) x)).resolve_right
      (fun h => hx (hbase.mp h))
    rw [hz]
    exact Finset.sum_eq_zero (fun k _ => by simp [show ¬inCell S k x from fun h => hx h.1])

theorem splitSupports_primitive (hq : 2≤q) (S : Finset (Fin L)) :
    primitive (pureTensor (q:=q) (L:=L)) (splitSupports hq S) := by
  classical
  apply (primitive_iff_independent _ _).2
  let e : Option S ≃ (splitSupports hq S : Type _) := Equiv.ofBijective
    (fun k => ⟨splitRow hq S k,Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun k l h => splitRow_injective hq S (congrArg Subtype.val h),by
      intro a
      obtain ⟨k,_,hk⟩ := Finset.mem_map.mp a.property
      exact ⟨k,Subtype.ext hk⟩⟩
  apply (linearIndependent_equiv e).mp
  exact splitRows_independent hq S

theorem splitSupports_frequency (hq : 2≤q) (S : Finset (Fin L)) :
    frequency (pureTensor (q:=q) (L:=L)) (splitSupports hq S)=
      pureTensor (fun _ => combinedAxis hq) := by
  unfold frequency splitSupports
  rw [Finset.sum_map]
  exact splitRows_sum hq S

theorem splitSupports_varying (hq : 2≤q) (S : Finset (Fin L)) :
    varying (fun x : PureRow q L => x) (splitSupports hq S)=S := by
  classical
  ext j
  simp only [varying,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,b,hb,hne⟩
    by_contra hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hb
    exact hne (by simp [splitRow,hj])
  · intro hj
    let k : Option S := some ⟨j,hj⟩
    refine ⟨splitRow hq S k,Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩,
      splitRow hq S none,Finset.mem_map.mpr ⟨none,Finset.mem_univ _,rfl⟩,?_⟩
    simpa [k,splitRow,hj] using axis_ne hq

theorem tensor_fiber_lower (hq : 2≤q) (hL : 1≤L) (hd : 1≤d) (hsize : d-1≤L) :
    L.choose (d-1) ≤ K (fun row : PureRow q L => pureTensor row) d := by
  classical
  let f := pureTensor (fun _ : Fin L => combinedAxis hq)
  have hinj : Set.InjOn (splitSupports hq) ↑((univ : Finset (Fin L)).powersetCard (d-1)) := by
    intro S _ T _ he
    have hh := congrArg (varying (fun row : PureRow q L => row)) he
    simpa only [splitSupports_varying] using hh
  have hmap : ∀ S∈(univ : Finset (Fin L)).powersetCard (d-1),
      splitSupports hq S∈fiber (pureTensor (q:=q) (L:=L)) d f := by
    intro S hS
    have hc := (Finset.mem_powersetCard.mp hS).2
    simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨by rw [splitSupports_card,hc]; omega,splitSupports_primitive hq S,splitSupports_frequency hq S⟩
  have h := Finset.card_le_card_of_injOn (splitSupports hq) hmap hinj
  rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at h
  exact h.trans (Finset.le_sup (f:=fun v : TensorSpace q L => (fiber pureTensor d v).card) (Finset.mem_univ f))

end
end Nightfall.BinaryCharacterV1
