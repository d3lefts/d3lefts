import VolumeII.Inverse
import VolumeII.Stamps
namespace VolumeII.Dual
open Plant Arrival Packed Parity Commands Clock Deadline Finset
open Cases (Row)

theorem fixed {n b : ℕ} {l : Script} {rs : List (ℕ × Row)}
    (hn : 78 ≤ n) (time : timed n 0 l) (cost : l.length ≤ b)
    (pass : stamps (fun s => audit n s l) rs = many) : FixedBudget b (b+n) := by
  have bound := (budget l).trans cost
  refine ⟨Commands.normalize l,n,bound,Nat.add_le_add_right bound n,instructions time,?_⟩
  intro s hs
  obtain ⟨e,t⟩ := code s
  have hit : many.testBit (index s) = true :=
    (target ⟨index s,t⟩).2.mpr (by change 4 ≤ (survivors (index s)).card; rwa [e])
  rw [←pass] at hit
  obtain ⟨r,_,ok⟩ := stamped hit
  have z := sound hn time ok
  rwa [e] at z

theorem named {rs : List (ℕ × Script × Row)} (pass : stamps announcedOK rs = four) :
    NamedBudget 242 := by
  intro s hs
  obtain ⟨a,sub,card⟩ := exists_subset_card_eq hs
  obtain ⟨e,t⟩ := code a
  have hit : four.testBit (index a) = true :=
    (target ⟨index a,t⟩).1.mpr (by change (survivors (index a)).card = 4; rwa [e])
  rw [←pass] at hit
  obtain ⟨⟨l,r⟩,_,ok⟩ := stamped hit
  simp only [announcedOK,Bool.and_eq_true,beq_iff_eq] at ok
  have z := sound (by decide) ok.1.1.1 ok.2
  have u := restricted ok.1.2
  rw [e] at u z
  have bound := budget l
  rw [ok.1.1.2] at bound
  exact ⟨Commands.normalize l,234,by omega,instructions ok.1.1.1,by rwa [←unused sub u]⟩
end VolumeII.Dual
