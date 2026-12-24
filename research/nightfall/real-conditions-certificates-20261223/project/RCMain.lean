import RCStatements
import RCExamples
import RCQuantum
import RCTransport

/-! # Proofs of the certified statements -/

namespace Nightfall.RealCond

theorem scalarExtension : claimScalarExtension := by
  intro F K _ _ _ σ ι _ _ _ _ Φ W
  exact dRel_ext Φ W

theorem reduction : claimReduction := by
  classical
  intro K _ _ σ ι _ _ _ _ Φ hΦ
  exact ⟨map_idealOf hΦ, fun W hW => ⟨restrictedInter_eq hΦ W,
    fun r hr => preimage_editSet_eq_iff Φ hW hr⟩⟩

theorem collision : claimCollision := by
  intro K _ _ _ σ ι _ _ _ _ Φ W hW r hr
  exact certIdeal_ne_of_collision Φ hW hr

theorem defectSequence : claimDefectSequence := by
  intro K _ _ _ σ ι _ _ _ _ Φ hΦ W hW r hr hd
  have hN := restrictedInter_eq_idealOf hΦ hW hr hd
  have hJ : certIdeal Φ W r ≤ idealOf W ^ r := certIdeal_le_pow Φ W r
  have hP : idealOf W ^ r ≤ restrictedInter Φ W r := by
    rw [hN]
    exact Ideal.pow_le_self (by omega)
  exact ⟨hN, hJ, hP, quotient_exact hJ hP⟩

theorem duality : claimDuality := by
  intro K _ _ _ σ ι _ _ _ _ Φ hΦ W r
  exact defect_pairing hΦ W r

theorem monotone : claimMonotone := by
  intro K _ _ _ σ ι _ _ _ _ Φ hΦ W r hr h
  exact saturated_of_succ hΦ W hr h

theorem threshold : claimThreshold := by
  intro K _ _ _ σ ι _ _ _ _ Φ hΦ W hW
  have : Infinite K := CharZero.infinite K
  exact ⟨tau_isGreatest hΦ hW, tau_eq_dRel_iff_defect hΦ hW⟩

theorem gap : claimGap := by
  intro K _ _ _ q hq
  refine ⟨exists_generic K q, fun δ hδ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := gap_example hq hδ
  exact ⟨h1, gapSpace_ne_top K q, h2, h3, fun h r hr => gap_defects hq hδ hr⟩

theorem momentDuality : claimMoments := by
  intro K _ _ σ ι _ _ _ _ Φ W r
  exact ⟨fun hr => defect_eq_moments _ _ hr, fun Y t => mem_moments_iff r Y t,
    fun _ hΦ => certIdeal_eq_pow_iff hΦ W r⟩

theorem distanceBound : claimDistanceBound := by
  intro V _ _ _ κ α β _ _ _ D ψ m hm a x hx b hb z ε hε
  exact distance_bound D ψ hm a x hx b hb z ε hε

theorem oddRealized : claimOddRealized := by
  intro σ ι _ _ _ _ Φ W r hr t ht
  exact odd_defect_realized Φ W hr ht

theorem blindness : claimBlindness := by
  intro σ ι _ _ _ _ Φ hΦ W hW
  exact ⟨fun k => blind_iff hΦ hW k, fun K _ _ _ _ => tau_ext_le hW⟩

theorem evenCodeThreshold : claimEvenCode := by
  intro K _ _ _
  obtain ⟨h1, h2⟩ := even_example K
  exact ⟨evenCode_injective K, evenSpace_ne_top K, h1, h2⟩

theorem chain : claimChain := by
  intro σ ι _ _ _ _ Φ hΦ K _ _ _ _
  exact ⟨fun W hW ζ hζ => threshold_chain hΦ hW ζ hζ, fun h0 => threshold_point hΦ h0⟩

theorem linearObstruction : claimLinearObstruction := by
  intro K _ _ _ σ ι _ _ _ _ Φ W r hr hd
  exact linear_obstruction Φ W hr hd

theorem positiveObstruction : claimPositiveObstruction := by
  intro V _ _ Z
  exact ⟨fun D m hm => ⟨moments_inter_posMoments hm D Z, posMoments_inter hm D Z⟩,
    fun r hr hZ => posMoments_odd hr hZ⟩

theorem transport : claimTransport := by
  intro K _ _ _ σ ι σ' ι' _ _ _ _ _ _ _ _ Φ W Φ' W' hΦ hΦ' hW T
  exact ⟨T.map_defect, fun r y hy h0 => ⟨⟨T.map_code y hy.1, T.map_localSet r y hy.2⟩,
    fun h => h0 (T.injOn y hy.1 h)⟩, T.finrank_defect_le, T.target_proper hΦ hW,
    T.dRel_le hΦ hW, T.tau_le hΦ hΦ' hW⟩

theorem lawTransport : claimLawTransport := by
  intro V V' _ _ _ _ r T Y Y' h t ht
  exact isLawMoment_map r T h ht

end Nightfall.RealCond
