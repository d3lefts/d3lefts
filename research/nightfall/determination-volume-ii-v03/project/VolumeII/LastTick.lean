import VolumeII.Observation
import VolumeII.Stamps
/-! At an earlier deadline, a decoder whose final column vanishes
still works. A nonzero last column alone is inconclusive. For every
claimed exception we check its trace by applying both selectors. -/
namespace VolumeII.Dual
open Arrival Packed Commands Clock
open Cases (Row)
set_option maxHeartbeats 180000

def missing (m : ℕ) (l : Script) (cs : List (ℕ × Row)) :=
  cs.all fun t => late m t.1 l t.2

def shortens (m : ℕ) (rs cs : List (ℕ × Row)) :=
  rs.all fun t => (cs.map Prod.fst).contains t.1 ||
    ((t.2.1 ||| t.2.2) >>> (156*m) == 0)

def Profile (l : Script) (m : ℕ) (count : ℕ) (cs : List (ℕ × Row)) : Prop :=
  (cs.map Prod.fst).toFinset.card = count ∧
  (∀ s ∈ (cs.map Prod.fst), s < 256 ∧ 4 ≤ (survivors s).card) ∧
  ∀ s < 256, 4 ≤ (survivors s).card →
    (lossless (history s l) (m+1) ∧
      (¬ lossless (history s l) m ↔ s ∈ cs.map Prod.fst))

theorem shorten {n s : ℕ} {l : Script} {r : Row}
    (p : (r.1 ||| r.2) >>> (156*n) = 0) (ok : audit (n+1) s l r = true) :
    audit n s l r = true := by
  simp only [audit,Bool.and_eq_true,beq_iff_eq] at ok ⊢
  exact ⟨⟨⟨ok.1.1.1,p⟩,ok.1.2⟩,ok.2⟩

theorem exact_profile {m count : ℕ} {l : Script} {rs cs : List (ℕ × Row)}
    (t : 234 ≤ m ∧ m < 390 ∧ timed m 0 l = true ∧ timed (m+1) 0 l = true ∧
      timed 390 0 l = true)
    (pass : stamps (fun s => audit (m+1) s l) rs = many)
    (size : (cs.map Prod.fst).toFinset.card = count)
    (live : ∀ s ∈ (cs.map Prod.fst), s < 256 ∧ 4 ≤ (survivors s).card)
    (fail : missing m l cs = true) (succ : shortens m rs cs = true) :
    Profile l m count cs := by
  obtain ⟨lo,hi,early,full,long⟩ := t
  have low : 78 ≤ m := le_trans (by decide : 78 ≤ 234) lo
  refine ⟨size,live,?_⟩
  intro s hs a
  have hit : many.testBit s = true := (target ⟨s,hs⟩).2.mpr a
  rw [←pass] at hit
  obtain ⟨r,mem,ok⟩ := stamped (s:=s) (check:=fun i => audit (m+1) i l) (l:=rs) hit
  have yes := Dual.sound (n:=m+1) (s:=s) (l:=l) (r:=r) (low.trans (Nat.le_succ _)) full ok
  refine ⟨yes,?_,?_⟩
  · intro h
    unfold shortens at succ
    have b := List.all_eq_true.mp succ (s,r) mem
    simp only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at b
    rcases b with p|p
    · exact p
    · exact (h (Dual.sound (s:=s) (l:=l) (r:=r) low early
        (shorten (s:=s) (l:=l) (r:=r) p ok))).elim
  · intro h
    obtain ⟨⟨i,z⟩,mem',e⟩ := List.mem_map.mp h
    change i=s at e
    subst i
    unfold missing at fail
    have q : late m s l z = true := List.all_eq_true.mp fail (s,z) mem'
    exact witness (m:=m) (s:=s) (l:=l) (z:=z) lo hi long q
end VolumeII.Dual
