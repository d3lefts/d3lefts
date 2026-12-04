import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 5 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_20 (h : Fin 32) : orbitBlockCheck (640 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_21 (h : Fin 32) : orbitBlockCheck (672 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_22 (h : Fin 32) : orbitBlockCheck (704 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_23 (h : Fin 32) : orbitBlockCheck (736 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
