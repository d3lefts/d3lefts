import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 6 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_24 (h : Fin 32) : orbitBlockCheck (768 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_25 (h : Fin 32) : orbitBlockCheck (800 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_26 (h : Fin 32) : orbitBlockCheck (832 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_27 (h : Fin 32) : orbitBlockCheck (864 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
