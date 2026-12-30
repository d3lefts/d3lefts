import VolumeII.LastTick
import VolumeII.Drop

/-! The first successful passive deadline and all ranks at the final
two deadlines, for one literal 18-command word. -/
noncomputable section
namespace VolumeII.WordDeadline
open Arrival Dual Packed Commands
open scoped Classical

def plan : Script := [(52, 3), (75, 5), (77, 7), (78, 4), (79, 6), (82, 2), (87, 1), (90, 0), (107, 5), (111, 3), (143, 0), (153, 6), (158, 1), (159, 2), (160, 7), (166, 5), (167, 4), (179, 3)]

def ready (m : ℕ) : Prop :=
  ∀ s < 256, 4 ≤ (survivors s).card → lossless (history s plan) m

def goal : Prop :=
  IsLeast {m : ℕ | ready m} 238 ∧ plan.length + 238 = 256 ∧
  ∀ s < 256, 4 ≤ (survivors s).card →
    (¬ lossless (history s plan) 237 ↔ s = 58) ∧
    Fintype.card (Output (history s plan) 237) = (if s = 58 then 3^234 else 3^235) ∧
    Fintype.card (Output (history s plan) 238) = 3^235

end VolumeII.WordDeadline
