import GEKeyTraceSmooth
import GEKeyPSDCovariance
import GEKeyAllCopies

namespace Nightfall.GEv6.FullRank
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem left_local_center_is_centered (ρ : Sq (I × J)) (X : Sq I) :
    centerAtState ρ (localLeft (J:=J) X) =
      localLeft (J:=J) (X - jointTrace ρ X 1 • 1) := by
  change localLeft (J:=J) X - jointTrace ρ X 1 • 1 =
    faithful_left_linear (X - jointTrace ρ X 1 • 1)
  rw [map_sub, map_smul]
  change _ = localLeft (J:=J) X -
    jointTrace ρ X 1 • localLeft (J:=J) (1 : Sq I)
  simp [localLeft,Matrix.one_kronecker_one]

theorem right_local_center_is_centered (ρ : Sq (I × J)) (Y : Sq J) :
    centerAtState ρ (localRight (I:=I) Y) =
      localRight (I:=I) (Y - jointTrace ρ 1 Y • 1) := by
  change localRight (I:=I) Y - jointTrace ρ 1 Y • 1 =
    faithful_right_linear (Y - jointTrace ρ 1 Y • 1)
  rw [map_sub, map_smul]
  change _ = localRight (I:=I) Y -
    jointTrace ρ 1 Y • localRight (I:=I) (1 : Sq J)
  simp [localRight,Matrix.one_kronecker_one]

theorem product_unit_trace_center_cross_zero (X : Sq I) (Y : Sq J) :
    let σ := mixedUnitDensity (I × J)
    tracePair σ (centerAtState σ (localLeft (J:=J) X))
      (centerAtState σ (localRight (I:=I) Y)) = 0 := by
  dsimp only
  rw [left_local_center_is_centered, right_local_center_is_centered, local_cross_trace]
  have h : jointTrace (mixedUnitDensity (I × J)) 1
    (Y - jointTrace (mixedUnitDensity (I × J)) 1 Y • 1) = 0 := by
    simp [joint_trace_sub_right, joint_trace_smul_right, joint_trace_one,
      mixed_unit_density_trace_one]
  exact (mixed_joint_trace_factor _ _).trans (by rw [h,mul_zero])

theorem smoothed_maximal_correlation_le
    (ρ : Sq (I × J)) (hρ : ρ.PosSemidef) (htρ : ρ.trace = 1)
    (d : ℝ) (hd : 0 ≤ d) (hdom : (d • mixedUnitDensity (I × J) - ρ).PosSemidef)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    quantumMaximalCorrelation (stateMix ρ (mixedUnitDensity (I × J)) t) ≤
      max (quantumMaximalCorrelation ρ) (d/(1+d)) := by
  let σ := mixedUnitDensity (I × J)
  let τ := stateMix ρ σ t
  have hσ : σ.PosDef := mixed_unit_density_posDef
  have htσ : σ.trace = 1 := mixed_unit_density_trace_one
  have hτ : τ.PosDef := state_mix_posDef ρ σ hρ hσ t ht ht1
  have htτ : τ.trace = 1 := state_mix_trace_one ρ σ htρ htσ t
  have hm : 0 ≤ quantumMaximalCorrelation ρ :=
    psd_quantum_maximal_correlation_nonnegative ρ hρ
  unfold quantumMaximalCorrelation
  change sSup (insert 0 (maximalCorrelationValues τ)) ≤ _
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact hm.trans (le_max_left _ _)
  · obtain ⟨X,Y,hX,hY,hNX,hNY,rfl⟩ := hz
    let A := localLeft (J:=J) X
    let B := localRight (I:=I) Y
    have hzρ : ‖tracePair ρ (centerAtState ρ A) (centerAtState ρ B)‖ ≤
        quantumMaximalCorrelation ρ *
        Real.sqrt (tracePair ρ (centerAtState ρ A) (centerAtState ρ A)).re *
        Real.sqrt (tracePair ρ (centerAtState ρ B) (centerAtState ρ B)).re := by
      dsimp [A,B]
      rw [left_local_center_is_centered, right_local_center_is_centered, local_cross_trace]
      have hx := (joint_trace_centered_means ρ htρ X Y _ _ rfl rfl).1
      have hy := (joint_trace_centered_means ρ htρ X Y _ _ rfl rfl).2
      exact psd_centered_operator_covariance_le ρ hρ _ _ hx hy
    have h := regularized_trace_pair_cap ρ σ A B hρ hσ htρ htσ d
      (quantumMaximalCorrelation ρ) t hd hdom hm ht ht1
      (product_unit_trace_center_cross_zero X Y) hzρ
    have hcA : centerAtState τ A = A := by
      have hmean : traceMean τ A = 0 := hX
      simp [centerAtState,hmean]
    have hcB : centerAtState τ B = B := by
      have hmean : traceMean τ B = 0 := hY
      simp [centerAtState,hmean]
    dsimp only at h
    change ‖tracePair τ (centerAtState τ A) (centerAtState τ B)‖ ≤ _ at h
    rw [hcA, hcB] at h
    dsimp [A,B] at h
    rw [local_cross_trace, localLeft_norm_trace, localRight_norm_trace, hNX, hNY] at h
    simpa [quantumMaximalCorrelation] using h

end
end Nightfall.GEv6.FullRank
