import VolumeII.Disposition
import VolumeII.DecodeAnnounced
import VolumeII.Decode16
import VolumeII.Decode17
import VolumeII.Decode18
import VolumeII.Decode19
import VolumeII.Decode20
import VolumeII.Decode21
import VolumeII.DecodeControl

/-! Theorems 18.1 and 18.2, with no finite-test premises. -/
namespace VolumeII.Checked
open Packed Decoders Arrival Parity

theorem theorem18_1 : IsLeast {d | NamedBudget d} 242 := by
  refine ⟨Dual.named announcedPass,?_⟩
  intro d h
  let s : Mask := {0,1,2,3}
  obtain ⟨w,n,k,_,f⟩ := h s (by decide)
  exact (announced_deadline (s:=s) (by decide) le_rfl f).2.2.trans k

theorem at16 : FixedBudget 16 272 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass16

theorem at17 : FixedBudget 17 267 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass17

theorem at18 : FixedBudget 18 266 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass18

theorem at19 : FixedBudget 19 260 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass19

theorem at20 : FixedBudget 20 259 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass20

theorem at21 : FixedBudget 21 258 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) pass21

theorem atControl : FixedBudget 16 280 :=
  Dual.fixed (by decide) (by decide +kernel) (by decide +kernel) passControl

theorem theorem18_2 :
    IsLeast {b | ∃ d, FixedBudget b d} 16 ∧ FixedBudget 16 272 ∧
    FixedBudget 21 258 ∧ ∀ b d, FixedBudget b d → 252 ≤ d := by
  refine ⟨⟨⟨_,at16⟩,?_⟩,at16,at21,?_⟩
  · rintro b ⟨d,w,n,c,_,_,f⟩
    exact (physical_fixed_lower n b w c f).1
  · rintro b d ⟨w,n,_,c,_,f⟩
    exact (physical_fixed_lower n _ w le_rfl f).2.trans c

theorem decoder_controls :
    let z := choices[0]!
    let r := z.2.2
    Dual.audit 234 z.1 z.2.1 r = true ∧
    Dual.audit 233 z.1 z.2.1 r = false ∧
    Dual.audit 234 z.1 z.2.1 (r.1 ^^^ (1 <<< (78*156)),r.2) = false ∧
    Dual.audit 234 z.1 z.2.1 (r.1 ||| 1,r.2) = false ∧
    Dual.audit 234 z.1 z.2.1 r.swap = false ∧
    Dual.audit 234 0 z.2.1 r = false := by decide +kernel
end VolumeII.Checked
