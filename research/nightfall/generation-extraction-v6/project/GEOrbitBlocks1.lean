import GEOrbitWitnessCore
namespace Nightfall.GEv6
/- Kernel-only check shard 1 (128 blocks). -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_4 (h : Fin 32) : orbitBlockCheck (128 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_5 (h : Fin 32) : orbitBlockCheck (160 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_6 (h : Fin 32) : orbitBlockCheck (192 + h.val) = true := by
  fin_cases h <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_blocks_7 (h : Fin 32) : orbitBlockCheck (224 + h.val) = true := by
  fin_cases h <;> decide +kernel

end Nightfall.GEv6
