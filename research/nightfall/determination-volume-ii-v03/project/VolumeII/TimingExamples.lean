import VolumeII.Experiment
namespace VolumeII.Cases
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem staggered : ranks 234 announced[0]!.2 15 = (235,234,234) := by decide +kernel
theorem cancellation : (ranks 234 burst 15).1 = 163 := by decide +kernel
end VolumeII.Cases
