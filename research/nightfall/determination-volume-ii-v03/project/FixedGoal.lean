import VolumeII.Certificates

/-! The fixed experiment in Chapter 18. The word is chosen before the
working switches are known. Every disabled call is charged. -/
namespace VolumeII.Fixed256

def goal : Prop := Packed.FixedBudget 19 256

end VolumeII.Fixed256
