import GEKeyCoordinateForm
import GEKeyBornCovariance
import GEKeyGramTest

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

variable {D I J U V : Type*} [Fintype D] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
variable [DecidableEq D] [DecidableEq I] [DecidableEq J] [DecidableEq U] [DecidableEq V]

def traceCoordSynth (A : Module.Basis U ℂ (Sq I)) (x : U → ℂ) : Sq I :=
  ∑ i, x i • A i

theorem trace_coord_synth_map (A : Module.Basis U ℂ (Sq I))
    (L : Sq I →ₗ[ℂ] Sq D) (x : U → ℂ) :
    L (traceCoordSynth A x) = ∑ i, x i • L (A i) := by
  simp only [traceCoordSynth, map_sum, map_smul]

theorem trace_coord_synth_pair (ρ : Sq D)
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J))
    (L : Sq I →ₗ[ℂ] Sq D) (R : Sq J →ₗ[ℂ] Sq D)
    (x : U → ℂ) (y : V → ℂ) :
    tracePair ρ (L (traceCoordSynth A x)) (R (traceCoordSynth B y)) =
      star x ⬝ᵥ ((fun i j => tracePair ρ (L (A i)) (R (B j)) : Matrix U V ℂ) *ᵥ y) := by
  rw [trace_coord_synth_map, trace_coord_synth_map, trace_pair_coordinate_sum]

theorem trace_coord_synth_energy (ρ : Sq D) (L : Sq I →ₗ[ℂ] Sq D)
    (A : Module.Basis U ℂ (Sq I))
    (hA : ∀ i j, tracePair ρ (L (A i)) (L (A j)) = if i = j then 1 else 0)
    (x : U → ℂ) :
    (tracePair ρ (L (traceCoordSynth A x)) (L (traceCoordSynth A x))).re =
      coordinateEnergy x := by
  rw [trace_coord_synth_pair]
  have hm : (fun i j => tracePair ρ (L (A i)) (L (A j)) : Matrix U U ℂ) =
      (1 : Matrix U U ℂ) := by
    apply Matrix.ext
    intro i j
    change tracePair ρ (L (A i)) (L (A j)) = (1 : Matrix U U ℂ) i j
    rw [hA, Matrix.one_apply]
  rw [hm, Matrix.one_mulVec]
  rfl

theorem trace_coord_synth_mean (ρ : Sq D) (L : Sq I →ₗ[ℂ] Sq D)
    (A : Module.Basis U ℂ (Sq I))
    (hA : ∀ i j, tracePair ρ (L (A i)) (L (A j)) = if i = j then 1 else 0)
    (i0 : U) (x : U → ℂ) :
    tracePair ρ (L (A i0)) (L (traceCoordSynth A x)) = x i0 := by
  let e : U → ℂ := Pi.single i0 1
  have hs : traceCoordSynth A e = A i0 := by
    simp [traceCoordSynth, e, Pi.single_apply, ite_smul]
  have hp := trace_coord_synth_pair ρ A A L L e x
  rw [hs] at hp
  have hm : (fun i j => tracePair ρ (L (A i)) (L (A j)) : Matrix U U ℂ) =
      (1 : Matrix U U ℂ) := by
    apply Matrix.ext
    intro i j
    change tracePair ρ (L (A i)) (L (A j)) = (1 : Matrix U U ℂ) i j
    rw [hA, Matrix.one_apply]
  rw [hm, Matrix.one_mulVec] at hp
  have hsingle : star e = e := by
    funext j
    by_cases hj : j = i0 <;> simp [e, Pi.single_apply, hj]
  rw [hsingle] at hp
  simpa [e, single_dotProduct] using hp

def traceCrossMatrix (ρ : Sq (I × J))
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J)) : Matrix U V ℂ :=
  fun i j => tracePair ρ (localLeft (J:=J) (A i)) (localRight (I:=I) (B j))

theorem trace_cross_constant_row_column (ρ : Sq (I × J))
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J))
    (i0 : U) (j0 : V) (ha : A i0 = 1) (hb : B j0 = 1)
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
      if i = j then 1 else 0)
    (hB : ∀ i j, tracePair ρ (localRight (I:=I) (B i)) (localRight (I:=I) (B j)) =
      if i = j then 1 else 0) :
    (∀ j, traceCrossMatrix ρ A B i0 j = if j = j0 then 1 else 0) ∧
    (∀ i, traceCrossMatrix ρ A B i j0 = if i = i0 then 1 else 0) := by
  have hu : localLeft (J:=J) (A i0) = localRight (I:=I) (B j0) := by
    simp [ha, hb, localLeft, localRight]
  constructor
  · intro j
    change tracePair ρ (localLeft (J:=J) (A i0)) (localRight (I:=I) (B j)) = _
    rw [hu, hB]
    by_cases h : j = j0
    · subst j
      simp
    · simp [h, Ne.symm h]
  · intro i
    change tracePair ρ (localLeft (J:=J) (A i)) (localRight (I:=I) (B j0)) = _
    rw [← hu, hA]

theorem born_covariance_cross_coordinates [Nonempty I] [Nonempty J]
    (ρ : Sq (I × J)) (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (A : Module.Basis U ℂ (Sq I)) (B : Module.Basis V ℂ (Sq J))
    (i0 : U) (j0 : V) (ha : A i0 = 1) (hb : B j0 = 1)
    (hA : ∀ i j, tracePair ρ (localLeft (J:=J) (A i)) (localLeft (J:=J) (A j)) =
      if i = j then 1 else 0)
    (hB : ∀ i j, tracePair ρ (localRight (I:=I) (B i)) (localRight (I:=I) (B j)) =
      if i = j then 1 else 0)
    (x : U → ℂ) (y : V → ℂ) (hx : x i0 = 0) (hy : y j0 = 0) :
    ‖star x ⬝ᵥ (traceCrossMatrix ρ A B *ᵥ y)‖ ≤
      quantumMaximalCorrelation ρ * Real.sqrt (coordinateEnergy x) *
        Real.sqrt (coordinateEnergy y) := by
  let X := traceCoordSynth A x
  let Y := traceCoordSynth B y
  have hleft := trace_coord_synth_mean ρ (faithful_left_linear (I:=I) (J:=J)) A hA i0 x
  have hright := trace_coord_synth_mean ρ (faithful_right_linear (I:=I) (J:=J)) B hB j0 y
  change tracePair ρ (localLeft (J:=J) (A i0)) (localLeft (J:=J) X) = x i0 at hleft
  change tracePair ρ (localRight (I:=I) (B j0)) (localRight (I:=I) Y) = y j0 at hright
  have hX : jointTrace ρ X 1 = 0 := by
    simpa [ha,hx,localLeft,tracePair,jointTrace,Matrix.one_kronecker_one] using hleft
  have hY : jointTrace ρ 1 Y = 0 := by
    simpa [hb,hy,localRight,tracePair,jointTrace,Matrix.one_kronecker_one] using hright
  have hE := trace_coord_synth_energy ρ (faithful_left_linear (I:=I) (J:=J)) A hA x
  have hF := trace_coord_synth_energy ρ (faithful_right_linear (I:=I) (J:=J)) B hB y
  change localEnergy ρ (localLeft (J:=J)) X = coordinateEnergy x at hE
  change localEnergy ρ (localRight (I:=I)) Y = coordinateEnergy y at hF
  have hC := trace_coord_synth_pair ρ A B
    (faithful_left_linear (I:=I) (J:=J)) (faithful_right_linear (I:=I) (J:=J)) x y
  change tracePair ρ (localLeft (J:=J) X) (localRight (I:=I) Y) =
    star x ⬝ᵥ (traceCrossMatrix ρ A B *ᵥ y) at hC
  rw [← hC, local_cross_trace]
  have h := centered_operator_covariance_le ρ hρ ht X Y hX hY
  rw [hE,hF] at h
  exact h
end
end Nightfall.GEv6.FullRank
