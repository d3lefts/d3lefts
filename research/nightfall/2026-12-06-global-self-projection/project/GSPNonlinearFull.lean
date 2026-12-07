import GSPFixedCoordinate
import GSPExamples

namespace Nightfall.GSP.NonlinearFull
open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.Information Nightfall.GSP.AffineInformation
open Nightfall.GSP.Fano Nightfall.GSP.FixedCoordinate
noncomputable section

abbrev FullBlocks (V : Type) := FixedCoordinate.Blocks V (NonlinearFiber.Blocks V)

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  [Fintype V] [DecidableEq V] [Nontrivial V]

def pack (x : Plant (FullBlocks V)) : Examples.NonlinearState V :=
  ⟨x none,x (some false),if x (some true) then 1 else 0⟩

theorem label_eq :
    (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))=
      centerLabel (U:=V) (NonlinearFiber.output (V:=V)) := by
  funext x
  apply Prod.ext
  · rfl
  · cases h : x (some true) <;> simp [pack,Examples.nonlinearLabel,centerLabel,
      NonlinearFiber.output,drop,h]

theorem full_source_eq :
    independentLaw (uniform V) (NonlinearFiber.source V)=uniform (Plant (FullBlocks V)) := by
  classical
  letI (i : Option Bool) : Nonempty (FullBlocks V i) := by
    cases i <;> infer_instance
  rw [←uniform_product]
  funext x
  unfold independentLaw NonlinearFiber.source prodMass
  rw [Fintype.prod_option]
  rfl

theorem full_wyner :
    conditionalWyner (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
      (uniform (Plant (FullBlocks V)))=binaryEntropy (NonlinearFiber.s V)/2 := by
  rw [label_eq,←full_source_eq,conditional_center_wyner _ _ _ (uniform_total V)
    NonlinearFiber.source_nonneg]
  exact NonlinearFiber.nonlinear_pair_wyner_73

theorem full_entropy :
    (∑ y,sliceMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y *
      entropy (conditionalMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y)) =
      Real.log (Fintype.card V)/2+((1+NonlinearFiber.s V)/2)*
        binaryEntropy (NonlinearFiber.s V/(1+NonlinearFiber.s V)) := by
  rw [label_eq,←full_source_eq,conditional_center_entropy _ _ _ (uniform_total V)]
  exact NonlinearFiber.nonlinear_pair_conditional_entropy_73

/-- Both literal printed quantities, on the original three-owner
product source and central label, in bits. -/
theorem nonlinear_full_73 (n : ℕ) (hn : 1≤n) :
    let V := Fin n→ZMod 2
    let s := ((2:ℝ)⁻¹)^n
    conditionalWyner (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
      (uniform (Plant (FullBlocks V)))/Real.log 2=binaryEntropy s/(2*Real.log 2) ∧
    ((∑ y,sliceMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y *
      entropy (conditionalMass (fun x : Plant (FullBlocks V)=>Examples.nonlinearLabel (pack x))
        (uniform (Plant (FullBlocks V))) y))/Real.log 2) =
      (n:ℝ)/2+((1+s)/2)*(binaryEntropy (s/(1+s))/Real.log 2) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  dsimp only
  let V := Fin n→ZMod 2
  have hV : Fintype.card V=2^n := by simp [V]
  have hs : NonlinearFiber.s V=((2:ℝ)⁻¹)^n := by
    unfold NonlinearFiber.s
    rw [hV,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  have hl : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · rw [full_wyner,hs]
    ring
  · rw [full_entropy,hs,hV,Nat.cast_pow,Real.log_pow]
    field_simp [hl] <;> ring

open Filter Topology

/-- The two corrections in Proposition 7.3 actually vanish, so the
rectangle defect is n/2+o(1) while common information goes to zero. -/
theorem nonlinear_entropy_limits :
    Tendsto (fun n : ℕ=>binaryEntropy (((2:ℝ)⁻¹)^n)/(2*Real.log 2)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ=>
      ((1+((2:ℝ)⁻¹)^n)/2)*
        (binaryEntropy ((((2:ℝ)⁻¹)^n)/(1+((2:ℝ)⁻¹)^n))/Real.log 2) -
      binaryEntropy (((2:ℝ)⁻¹)^n)/(2*Real.log 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous binaryEntropy := by
    unfold binaryEntropy
    fun_prop
  have hzero : binaryEntropy 0=0 := by simp [binaryEntropy,Real.negMulLog]
  have hE : Tendsto (fun n : ℕ=>binaryEntropy (((2:ℝ)⁻¹)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,hzero] using hcont.continuousAt.tendsto.comp hpow
  have hW : Tendsto (fun n : ℕ=>binaryEntropy (((2:ℝ)⁻¹)^n)/(2*Real.log 2)) atTop (𝓝 0) := by
    simpa using hE.div_const (2*Real.log 2)
  refine ⟨hW,?_⟩
  have hden : Tendsto (fun n : ℕ=>1+((2:ℝ)⁻¹)^n) atTop (𝓝 1) := by
    simpa using hpow.const_add (1:ℝ)
  have hrat : Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n/(1+((2:ℝ)⁻¹)^n)) atTop (𝓝 0) := by
    have h := hpow.div hden (by norm_num)
    change Tendsto (fun n : ℕ=>((2:ℝ)⁻¹)^n/(1+((2:ℝ)⁻¹)^n)) atTop (𝓝 ((0:ℝ)/1)) at h
    simpa only [zero_div] using h
  have hEr : Tendsto (fun n : ℕ=>binaryEntropy (((2:ℝ)⁻¹)^n/(1+((2:ℝ)⁻¹)^n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,hzero] using hcont.continuousAt.tendsto.comp hrat
  have hC := (hden.div_const 2).mul (hEr.div_const (Real.log 2))
  simpa using hC.sub hW

end
end Nightfall.GSP.NonlinearFull
