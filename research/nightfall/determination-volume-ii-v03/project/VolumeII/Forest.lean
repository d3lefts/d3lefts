import VolumeII.Base
/-! Chapter 3, p. 12. A merge joins the roots of two disjoint subtrees,
keeping the left root exposed. A zero bonus also joins components of a
forest. Entry (b,j) fixes the root status and the exact selection size. -/
namespace VolumeII.Forest
open Finset

inductive Layout where
  | vertex (gain : ℚ)
  | merge (l r : Layout) (edge : ℚ)

def link (b c : Bool) (e : ℚ) := if b && c then e else 0

def feasible : Layout → Bool → ℕ → ℚ → Prop
  | .vertex v,b,j,x => j = b.toNat ∧ x = if b then v else 0
  | .merge l r e,b,j,x => ∃ k ≤ j, ∃ c u v, feasible l b (j-k) u ∧ feasible r c k v ∧
      x = u+v+link b c e

def combine (b : Bool) (e : ℚ) (j : ℕ)
    (a z : Bool → ℕ → Option ℚ) : List ℚ :=
  (List.range (j+1)).flatMap fun k =>
    [false,true].flatMap fun c => (a b (j-k)).toList.flatMap fun u =>
      (z c k).toList.map fun v => u+v+link b c e

def best : Layout → Bool → ℕ → Option ℚ
  | .vertex v,b,j => if j = b.toNat then some (if b then v else 0) else none
  | .merge l r e,b,j => (combine b e j (best l) (best r)).max?

theorem includes (b : Bool) (e x : ℚ) (j : ℕ) (a z : Bool → ℕ → Option ℚ) :
    x ∈ combine b e j a z ↔ ∃ k ≤ j, ∃ c u v, a b (j-k) = some u ∧ z c k = some v ∧
      x = u+v+link b c e := by
  simp only [combine,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false,Option.mem_toList,Nat.lt_succ_iff]
  constructor
  · rintro ⟨k,h,c,_,u,a',v,z',rfl⟩
    exact ⟨k,h,c,u,v,a',z',rfl⟩
  · rintro ⟨k,h,c,u,v,a',z',rfl⟩
    exact ⟨k,h,c,by cases c <;> simp,u,a',v,z',rfl⟩

theorem exact_entry (t : Layout) (b : Bool) (j : ℕ) :
    (∀ x, best t b j = some x → feasible t b j x) ∧
    ∀ x, feasible t b j x → ∃ y, best t b j = some y ∧ x ≤ y := by
  induction t generalizing b j with
  | vertex v =>
    by_cases h : j = b.toNat <;> simp [best,feasible,h]
  | merge l r e left right =>
    rw [best]
    constructor
    · intro x hx
      obtain ⟨k,h,c,u,v,p,q,eq⟩ := (includes ..).mp (List.max?_eq_some_iff.mp hx).1
      rw [feasible]
      exact ⟨k,h,c,u,v,(left _ _).1 u p,(right _ _).1 v q,eq⟩
    · intro x hx
      rw [feasible] at hx
      obtain ⟨k,h,c,u,v,p,q,rfl⟩ := hx
      obtain ⟨U,a,hu⟩ := (left _ _).2 u p
      obtain ⟨V,z,hv⟩ := (right _ _).2 v q
      have m : U+V+link b c e ∈ combine b e j (best l) (best r) :=
        (includes ..).mpr ⟨k,h,c,U,V,a,z,rfl⟩
      have E := List.max?_eq_some_max (List.ne_nil_of_mem m)
      exact ⟨_,E,(add_le_add_left (add_le_add hu hv) _).trans
        ((List.max?_eq_some_iff.mp E).2 _ m)⟩

theorem maximum (t : Layout) (b : Bool) (j : ℕ) (x : ℚ) :
    best t b j = some x ↔ IsGreatest {y | feasible t b j y} x := by
  obtain ⟨a,c⟩ := exact_entry t b j
  constructor
  · intro h
    refine ⟨a _ h,?_⟩
    intro y hy
    obtain ⟨z,e,l⟩ := c y hy
    rwa [Option.some.inj (e.symm.trans h)] at l
  · intro h
    obtain ⟨z,e,l⟩ := c _ h.1
    rwa [le_antisymm (h.2 (a _ e)) l] at e

def vertices : Layout → ℕ
  | .vertex _ => 1
  | .merge l r _ => vertices l + vertices r

/-- Count all candidate positions in tabulation, including infeasible splits.
There are two root states, two child states and j+1 possible splits. -/
def slots (K : ℕ) : Layout → ℕ
  | .vertex _ => 2*(K+1)
  | .merge l r _ => slots K l + slots K r + ∑ j ∈ range (K+1), 4*(j+1)

theorem work (K : ℕ) (t : Layout) :
    slots K t + 4*(K+1)^2 ≤ vertices t * (2*(K+1)+4*(K+1)^2) := by
  have b : (∑ j ∈ range (K+1), 4*(j+1)) ≤ 4*(K+1)^2 := by
    calc
      _ ≤ ∑ _j ∈ range (K+1), 4*(K+1) := sum_le_sum fun j h => by
        have := mem_range.mp h;omega
      _ = _ := by simp [smul_eq_mul];ring
  induction t with
  | vertex => simp [slots,vertices]
  | merge l r e a c => rw [slots,vertices,add_mul];omega
end VolumeII.Forest
