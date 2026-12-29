import VolumeII.Catalog
import VolumeII.Sample3
namespace VolumeII.Bench3
open Bench Sample3 Questions
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem source : families 3 = (first,second) := by decide +kernel
theorem setup : (Panel.queries 3).length = 13 ∧ columns 3 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 8 ∧
    pairs.length = 36 := by decide +kernel
theorem depth : legal 13 tree 6 = true ∧ leaves tree = pairs.length := by decide +kernel
theorem instances : witnesses pairs first second = true := by decide +kernel
theorem separate : Bench.unique (presented pairs) clean := by unfold Bench.unique; decide +kernel
theorem forcedPairs : necessary (presented pairs) essentials = true := by decide +kernel

theorem completePlan : fits tree first second = true := by decide +kernel
end VolumeII.Bench3
