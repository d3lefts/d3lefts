import IntegratedStatements
import PSDProof
import RobustMenuProof
import CorrectedProof
import ApplicationProof
import ClosureProof
import SupportPhaseProof
import TaskProof
import FourierProof
import SeedVisibilityProof

namespace BranchMagic

theorem prop66_counterexample : prop66Counterexample := by
  refine ⟨id, fun _ => (1 : ℝ) / 2, ?_, ?_⟩
  · intro x
    rfl
  · intro x e hx0 hx1 he
    change |x - (1 : ℝ) / 2| ≤ (1 : ℝ) / 2 ∧
      |x - (1 : ℝ) / 2| < (1 : ℝ)
    have h : |x - (1 : ℝ) / 2| ≤ (1 : ℝ) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨h, lt_of_le_of_lt h (by norm_num)⟩

end BranchMagic
