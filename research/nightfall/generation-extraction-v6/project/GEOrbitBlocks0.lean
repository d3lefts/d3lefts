import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 0 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_0 (h : Fin 32) : orbitBlockCheck (0 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_1 (h : Fin 32) : orbitBlockCheck (32 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_2 (h : Fin 32) : orbitBlockCheck (64 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_3 (h : Fin 32) : orbitBlockCheck (96 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
