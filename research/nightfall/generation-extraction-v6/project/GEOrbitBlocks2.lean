import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 2 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_8 (h : Fin 32) : orbitBlockCheck (256 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_9 (h : Fin 32) : orbitBlockCheck (288 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_10 (h : Fin 32) : orbitBlockCheck (320 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_11 (h : Fin 32) : orbitBlockCheck (352 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
