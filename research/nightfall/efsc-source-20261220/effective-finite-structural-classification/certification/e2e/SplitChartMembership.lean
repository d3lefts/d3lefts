import SplitCosetClosure

open Nightfall.PoweredClosure
namespace Nightfall.Flagship
variable {D K : Type} [Field K] [NumberField K] [Fintype D] [DecidableEq D]

theorem SplitCoset.holds_iff_chart (C : SplitCoset D K) (x : D → Kˣ) :
    C.Holds (torusPoint x) ↔
      (fun i => (x i : K)) ∈ Set.range (param C.paramPhase C.paramExponent) := by
  constructor
  · intro hx
    let u (i : D) := (torusPoint x (C.basis i)).toMul
    refine ⟨u,?_⟩
    rw [← C.decode_param]
    have h : C.decode (fun i => (C.phase i).toMul) u = C.decode u u :=
      C.decode_fixed_congr _ _ _ (fun i hi => (congrArg Additive.toMul (hx i hi)).symm)
    rw [h, C.decode_all]
  · rintro ⟨u,h⟩
    rw [← C.decode_param] at h
    have he : C.decode (fun i => (C.phase i).toMul) u = x := by
      funext i
      exact Units.ext (congrFun h i)
    rw [← he]
    intro i hi
    apply Additive.toMul.injective
    exact (C.decode_char _ _ i).trans (if_pos hi)

#print axioms SplitCoset.holds_iff_chart
end Nightfall.Flagship
