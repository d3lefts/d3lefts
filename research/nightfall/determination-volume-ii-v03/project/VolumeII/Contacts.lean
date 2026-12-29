import VolumeII.Trajectory
import VolumeII.Outage
import VolumeII.Calendar
namespace VolumeII.Network
open Plant Cuts Finset

def contacts (j : J) : Finset L := univ.filter fun i => Cases.circuit[j.val]!.testBit i.val

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem large : ∀ j, 5 ≤ (contacts j).card := by decide +kernel
theorem all_five : ∀ s ∈ (univ : Finset L).powersetCard 5, ∃ j, contacts j = s := by
  decide +kernel

end VolumeII.Network
