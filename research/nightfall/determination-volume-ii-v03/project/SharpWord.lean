import SharpGoal
import EighteenFixed

noncomputable section
namespace VolumeII.WordDeadline
open Arrival Dual Packed Commands
open Cases (Row)
open scoped Classical
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def critical : List (ℕ × Row) :=
  [(58, 0x304b3e80858301131b000878c04a003c1381ca8, 0x24010808604e28e4fe3281348139832062100)]

theorem wordProfile : Profile plan 237 1 critical :=
  exact_profile (rs := Eighteen256.rows) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem exactWord : goal := by
  have g := wordProfile.2.2
  refine ⟨⟨?_,?_⟩,by decide,?_⟩
  · exact fun s h k => (g s h k).1
  · intro n hn
    change ready n at hn
    by_contra! b
    have stop := (g 58 (by decide) (by decide)).2.mpr (by decide)
    apply stop
    intro x y e
    apply hn 58 (by decide) (by decide)
    intro i hi
    exact e i (by omega)
  · intro s hs h
    obtain ⟨full,short⟩ := g s hs h
    have key : ¬ lossless (history s plan) 237 ↔ s = 58 := by
      simpa [critical] using short
    refine ⟨key,?_,full_card full (by decide)⟩
    split
    next eq => exact drop_card (m:=237) full (by decide) (key.mpr eq)
    next ne => exact full_card (not_not.mp (mt key.mp ne)) (by decide)

end VolumeII.WordDeadline
