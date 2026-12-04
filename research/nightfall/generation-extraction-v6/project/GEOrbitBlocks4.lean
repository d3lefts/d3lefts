import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 4 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_16 (h : Fin 32) : orbitBlockCheck (512 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_17 (h : Fin 32) : orbitBlockCheck (544 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_18 (h : Fin 32) : orbitBlockCheck (576 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_19 (h : Fin 32) : orbitBlockCheck (608 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
