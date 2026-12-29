import VolumeII.Catalog
import VolumeII.Sample2
namespace VolumeII.Bench2
open Bench Sample2 Questions
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem source : families 2 = (first,second) := by decide +kernel
theorem setup : (Panel.queries 2).length = 4 ∧ columns 2 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 3 ∧
    pairs.length = 5 := by decide +kernel
theorem depth : legal 4 tree 3 = true ∧ leaves tree = pairs.length := by decide +kernel
theorem instances : witnesses pairs first second = true := by decide +kernel
theorem separate : Bench.unique (presented pairs) clean := by unfold Bench.unique; decide +kernel
theorem forcedPairs : necessary (presented pairs) essentials = true := by decide +kernel

theorem hard : truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 3 ∧ ∀ i : Fin 4,
    (others.toFinset.filter fun x => bit 4 i x ≠ bit 4 i truth).card ≤ 1 := by decide +kernel

theorem completePlan : fits tree first second = true := by decide +kernel
end VolumeII.Bench2
