import GEEndpoint58Statements
import GECommonSubcodeEntropy

namespace Nightfall.GEv6.Endpoint58
open Finset Classical Nightfall.GEv6 Nightfall.GEv6.LocalMove
open Nightfall.GEv6.ParallelOptimum Nightfall.GEv6.Mix
noncomputable section

/-- The input's coset entropy is exactly the information charge of the
representative-indexed generator. Reuses the actual normalized law,
rather than charging the entropy of the redundant representative. -/
theorem invariant_generation : invariantGenerationClaim := by
  intro n C p hp hp1 hi
  have hm := invariant_coset_mixture C p hi
  refine ⟨hm, ?_⟩
  unfold generatorInfo
  rw [hm]
  simp_rw [affineRow_entropy]
  rw [← sum_mul, hp1, one_mul, invariant_coset_entropy C p hp hp1 hi]
  ring

end
end Nightfall.GEv6.Endpoint58
