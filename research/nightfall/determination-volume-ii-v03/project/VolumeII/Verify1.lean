import VolumeII.Catalog
import VolumeII.Sample1
namespace VolumeII.Bench1
open Bench Sample1 Questions
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem source : families 1 = (first,second) := by decide +kernel
theorem setup : (Panel.queries 1).length = 1 ∧ columns 1 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 1 ∧
    pairs.length = 2 := by decide +kernel
theorem depth : legal 1 tree 1 = true ∧ leaves tree = pairs.length := by decide +kernel
theorem instances : witnesses pairs first second = true := by decide +kernel
theorem separate : Bench.unique (presented pairs) clean := by unfold Bench.unique; decide +kernel
theorem forcedPairs : necessary (presented pairs) essentials = true := by decide +kernel

theorem hard : truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 1 ∧ ∀ i : Fin 1,
    (others.toFinset.filter fun x => bit 1 i x ≠ bit 1 i truth).card ≤ 1 := by decide +kernel

theorem completePlan : fits tree first second = true := by decide +kernel
end VolumeII.Bench1
