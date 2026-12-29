import VolumeII.Packed
/-! Soundness of a second exact, packed elimination algorithm.
Acceptance requires actual unit equations for all 156 hidden coordinates.
No pivot counts, proposed rank or numerical tolerances enter the soundness proof. -/
namespace VolumeII.Packed
open Cases (Row add)
open Plant Deadline
abbrev Work := List Row × List Row
def normalize (k : ℕ) (r : Row) := if r.2.testBit k then r.swap else r
def clear (k : ℕ) (p r : Row) :=
  if r.1.testBit k then add r p.swap else if r.2.testBit k then add r p else r
def sweep (w : Work) (k : ℕ) : Work :=
  match w.1.find? (fun r => (r.1 ||| r.2).testBit k) with
  | none => w
  | some a =>
    let p := normalize k a
    (w.1.map (clear k p),p :: w.2.map (clear k p))
def finish (rows : List Row) :=
  ((List.range 156).foldl sweep (rows,[])).2 == ((List.range 156).reverse.map unit)

variable (x y : Input)
def EqRow (r : Row) := valid r ∧ dot x r = dot y r
def holds (l : List Row) := ∀ r ∈ l, EqRow x y r

variable {x y} {r s : Row}
theorem EqRow.plus (p : EqRow x y r) (q : EqRow x y s) : EqRow x y (add r s) := by
  have a := means.plus (show means x r (dot y r) from p) (show means x s (dot y s) from q)
  have b := means.plus (show means y r (dot y r) from ⟨p.1,rfl⟩) (show means y s (dot y s) from ⟨q.1,rfl⟩)
  exact ⟨a.1,a.2.trans b.2.symm⟩

theorem EqRow.neg (p : EqRow x y r) : EqRow x y r.swap := by
  have a := means.neg (show means x r (dot y r) from p)
  have b := means.neg (show means y r (dot y r) from ⟨p.1,rfl⟩)
  exact ⟨a.1,a.2.trans b.2.symm⟩

theorem sweep_sound (w : Work) (k : ℕ) (l : holds x y w.1) (d : holds x y w.2) :
    holds x y (sweep w k).1 ∧ holds x y (sweep w k).2 := by
  unfold sweep
  split
  next => exact ⟨l,d⟩
  next a e =>
    have good : EqRow x y (normalize k a) := by
      have f := l a (List.mem_of_find?_eq_some e)
      unfold normalize;split
      · exact f.neg
      · exact f
    have both (u : List Row) (h : holds x y u) :
        holds x y (u.map (clear k (normalize k a))) := by
      intro _ m
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
      have f := (show holds x y u from ‹holds x y u›) t h
      unfold clear
      split
      · exact f.plus good.neg
      · split
        · exact f.plus good
        · exact f
    refine ⟨both _ l,?_⟩
    intro b m
    rcases List.mem_cons.mp m with h|h
    · rw [h];exact good
    · exact both _ d _ h

theorem fold_sound (w : Work) (ks : List ℕ) (l : holds x y w.1) (d : holds x y w.2) :
    holds x y (ks.foldl sweep w).2 := by
  induction ks generalizing w with
  | nil => exact d
  | cons k ks ih =>
    obtain ⟨p,q⟩ := sweep_sound _ k l d
    exact ih _ p q

theorem finish_sound {l : List Row} (h : holds x y l) (ok : finish l) : x = y := by
  have a := fold_sound (x:=x) (y:=y) (l,[]) (List.range 156) h (by simp [holds])
  rw [show ((List.range 156).foldl sweep (l,[])).2 = _ from beq_iff_eq.mp ok] at a
  have same (k : ℕ) (bound : k < 156) := (a (unit k)
    (List.mem_map.mpr ⟨k,List.mem_reverse.mpr (List.mem_range.mpr bound),rfl⟩)).2
  funext j
  let i : J := j
  have t := i.val_lt
  obtain ⟨p,q⟩ := basis x t
  obtain ⟨b,c⟩ := basis y t
  have e : x (i.val:J) = y (i.val:J) := Prod.ext
    (p.2.symm.trans ((same _ (by omega)).trans b.2))
    (q.2.symm.trans ((same _ (by omega)).trans c.2))
  rw [ZMod.natCast_zmod_val] at e
  exact e
end VolumeII.Packed
