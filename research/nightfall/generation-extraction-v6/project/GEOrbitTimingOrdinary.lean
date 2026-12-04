import GEOrbitWitnessCore
namespace Nightfall.GEv6
/-- Same eight orbit blocks in both benchmark modules. No native assertions. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orbit_timing_ordinary (h : Fin 8) : orbitBlockCheck h.val = true := by
  fin_cases h <;> decide
end Nightfall.GEv6
