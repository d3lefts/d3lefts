import V05Statements
import DurationCount
import SharpWord
import FasterFixed
import TwentyData
import VolumeII.Complete

/-! The revised fixed-word theorem, the conditional transfer to budget
statements and the three supplementary pairs of final ranks on page 62. -/
noncomputable section
namespace VolumeII.Edition
open Arrival Packed Commands Dual FixedCount
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem fixed : fixedTarget := by
  obtain ⟨price,slow,_,lo⟩ := Checked.theorem18_2
  exact ⟨price,slow,Eighteen256.feasible,Fixed256.feasible,lo⟩

theorem budget254 : transferTarget := by
  rintro a b c d _ _ ⟨w,n,_,total,law,h⟩
  have v := (FixedCount.transfer a b c d w n law h).2.1
  exact (Nat.le_add_right 254 _).trans (v.trans total)

theorem profile19 : Profile plan19 236 21 late19 :=
  exact_profile (rs := Fixed256.rows) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem profile20 : Profile plan20 236 14 late20 :=
  exact_profile (rs := rows20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem budget20 : Packed.FixedBudget 20 257 :=
  Dual.fixed (n := 237) (b := 20) (l := plan20) (rs := rows20)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem supplementary : additionalRanksTarget := by
  intro s hs ha
  exact ⟨Critical.from_profile (by decide) profile19 hs ha,
    Critical.from_profile (by decide) profile20 hs ha,
    Critical.from_profile (by decide) WordDeadline.wordProfile hs ha⟩

end VolumeII.Edition
