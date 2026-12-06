import GEKeyCovarianceMatrix
import GEKeyGramProjector
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder InnerProductSpace
noncomputable section
variable {I J U V : Type*}
variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

theorem coordinate_pair_cauchy (x y : U → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (coordinateEnergy x) * Real.sqrt (coordinateEnergy y) := by
  let a : EuclideanSpace ℂ U := WithLp.toLp 2 x
  let b : EuclideanSpace ℂ U := WithLp.toLp 2 y
  have h := norm_inner_le_norm (𝕜:=ℂ) a b
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) a, norm_eq_sqrt_re_inner (𝕜:=ℂ) b] at h
  simp only [RCLike.re_eq_complex_re] at h
  change ‖y ⬝ᵥ star x‖ ≤ Real.sqrt (x ⬝ᵥ star x).re *
    Real.sqrt (y ⬝ᵥ star y).re at h
  simpa only [dotProduct_comm y (star x), dotProduct_comm x (star x),
    dotProduct_comm y (star y), coordinateEnergy] using h

/-- Transfer a centered matrix Gram cap to arbitrary operators on the
underlying bipartite density, using a full basis on each side. -/
theorem physical_centered_covariance_of_gram [Nonempty I] [Nonempty J]
    (ρ : Sq (I × J)) (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J))
    (i0 : U) (j0 : V) (ha : A i0 = 1) (hb : B j0 = 1)
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
      if i = j then 1 else 0)
    (hB : ∀ i j, tracePair ρ (localRight (I:=I) (B i)) (localRight (I:=I) (B j)) =
      if i = j then 1 else 0)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hc : (centeredGramBound (constantCoordProjector j0) (μ^2) -
      (traceCrossMatrix ρ A B).conjTranspose * traceCrossMatrix ρ A B).PosSemidef)
    (X : Sq I) (Y : Sq J) (HX : jointTrace ρ X 1 = 0) (HY : jointTrace ρ 1 Y = 0) :
    ‖jointTrace ρ X.conjTranspose Y‖ ≤
      μ * Real.sqrt (localEnergy ρ (localLeft (J:=J)) X) *
        Real.sqrt (localEnergy ρ (localRight (I:=I)) Y) := by
  let x : U → ℂ := fun i => A.repr X i
  let y : V → ℂ := fun j => B.repr Y j
  have hsx : traceCoordSynth A x = X := A.sum_repr X
  have hsy : traceCoordSynth B y = Y := B.sum_repr Y
  have hx := trace_coord_synth_mean ρ (faithful_left_linear (I:=I) (J:=J)) A hA i0 x
  have hy := trace_coord_synth_mean ρ (faithful_right_linear (I:=I) (J:=J)) B hB j0 y
  rw [hsx,ha] at hx
  rw [hsy,hb] at hy
  change tracePair ρ (localLeft (J:=J) (1 : Sq I)) (localLeft (J:=J) X) = x i0 at hx
  change tracePair ρ (localRight (I:=I) (1 : Sq J)) (localRight (I:=I) Y) = y j0 at hy
  have hx' : jointTrace ρ X 1 = x i0 := by
    simpa [localLeft, tracePair, jointTrace, Matrix.one_kronecker_one] using hx
  have hy' : jointTrace ρ 1 Y = y j0 := by
    simpa [localRight, tracePair, jointTrace, Matrix.one_kronecker_one] using hy
  have hx0 : x i0 = 0 := hx'.symm.trans HX
  have hy0 : y j0 = 0 := hy'.symm.trans HY
  have hX := trace_coord_synth_energy ρ (faithful_left_linear (I:=I) (J:=J)) A hA x
  have hY := trace_coord_synth_energy ρ (faithful_right_linear (I:=I) (J:=J)) B hB y
  rw [hsx] at hX
  rw [hsy] at hY
  change localEnergy ρ (localLeft (J:=J)) X = coordinateEnergy x at hX
  change localEnergy ρ (localRight (I:=I)) Y = coordinateEnergy y at hY
  have hM := trace_coord_synth_pair ρ A B
    (faithful_left_linear (I:=I) (J:=J)) (faithful_right_linear (I:=I) (J:=J)) x y
  rw [hsx,hsy] at hM
  change tracePair ρ (localLeft (J:=J) X) (localRight (I:=I) Y) =
    star x ⬝ᵥ (traceCrossMatrix ρ A B *ᵥ y) at hM
  rw [local_cross_trace] at hM
  change jointTrace ρ X.conjTranspose Y = _ at hM
  rw [hM,hX,hY]
  let z := traceCrossMatrix ρ A B *ᵥ y
  have hE : coordinateEnergy z ≤ μ^2 * coordinateEnergy y :=
    centered_energy_of_gram_psd _ j0 (μ^2) hc y hy0
  have hS : Real.sqrt (coordinateEnergy z) ≤ μ * Real.sqrt (coordinateEnergy y) := by
    calc
      _ ≤ Real.sqrt (μ^2 * coordinateEnergy y) := Real.sqrt_le_sqrt hE
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ]
  exact (coordinate_pair_cauchy x z).trans (by
    calc
      _ ≤ Real.sqrt (coordinateEnergy x) * (μ * Real.sqrt (coordinateEnergy y)) :=
        mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
      _ = _ := by ring)
end
end Nightfall.GEv6.FullRank
