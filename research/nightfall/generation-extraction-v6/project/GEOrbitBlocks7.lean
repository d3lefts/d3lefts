import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 7 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_28 (h : Fin 32) : orbitBlockCheck (896 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_29 (h : Fin 32) : orbitBlockCheck (928 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_30 (h : Fin 32) : orbitBlockCheck (960 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_31 (h : Fin 32) : orbitBlockCheck (992 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
