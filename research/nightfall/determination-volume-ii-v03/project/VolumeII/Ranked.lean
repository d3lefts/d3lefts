import VolumeII.Drop
import VolumeII.Critical
/-! Numerical ranks in the source are log base 3 of the exact image sizes. -/
noncomputable section
namespace VolumeII.Critical
open Dual Arrival Commands Decoders Packed
open Cases (Row)
open scoped Classical

def Ranks (l : Script) (m : ℕ) (s : ℕ) (cs : List (ℕ × Row)) :=
  Fintype.card (Output (history s l) (m+1)) = 3^235 ∧
  Fintype.card (Output (history s l) m) =
    if s ∈ cs.map Prod.fst then 3^234 else 3^235

theorem from_profile {l : Script} {m k : ℕ} {cs : List (ℕ × Row)}
    (hm : 78 ≤ m) (p : Profile l m k cs) {s : ℕ}
    (hs : s < 256) (ha : 4 ≤ (survivors s).card) :
    Ranks l m s cs := by
  obtain ⟨full,t⟩ := p.2.2 s hs ha
  refine ⟨full_card full (hm.trans (Nat.le_succ m)),?_⟩
  split
  next yes => exact drop_card full hm (t.mpr yes)
  next no => exact full_card (not_not.mp (mt t.mp no)) hm

theorem last_tick_table (s : ℕ) (hs : s < 256) (ha : 4 ≤ (survivors s).card) :
    Ranks plan16 255 s failed16 ∧ Ranks plan17 249 s failed17 ∧
    Ranks plan18 247 s failed18 ∧ Ranks plan19 240 s failed19 ∧
    Ranks plan20 238 s failed20 ∧ Ranks plan21 236 s failed21 ∧
    Ranks planControl 263 s failedControl :=
  ⟨from_profile (by decide) profile16 hs ha, from_profile (by decide) profile17 hs ha,
   from_profile (by decide) profile18 hs ha, from_profile (by decide) profile19 hs ha,
   from_profile (by decide) profile20 hs ha, from_profile (by decide) profile21 hs ha,
   from_profile (by decide) profileControl hs ha⟩
end VolumeII.Critical
