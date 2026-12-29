import VolumeII.Experiment
namespace VolumeII.Cases
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
theorem wiring : wiringTest = true := by decide +kernel
theorem roster_witnesses : messages = true := by decide +kernel
end VolumeII.Cases
