import VolumeII.Certificates

/-! The fixed experiment in Chapter 18. The word is chosen before the
working switches are known. Every disabled call is charged. -/
namespace VolumeII.Eighteen256

def goal : Prop := Packed.FixedBudget 18 256

end VolumeII.Eighteen256
