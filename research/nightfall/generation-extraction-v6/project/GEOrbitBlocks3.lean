import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 3 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_12 (h : Fin 32) : orbitBlockCheck (384 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_13 (h : Fin 32) : orbitBlockCheck (416 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_14 (h : Fin 32) : orbitBlockCheck (448 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_15 (h : Fin 32) : orbitBlockCheck (480 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
