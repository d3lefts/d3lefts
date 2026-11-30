import Series
import LogAlgebra

namespace Nightfall.TensorCharacterV12.LogSupport
open Finset
open Nightfall.TensorCharacterV12.Wave5
set_option maxHeartbeats 10000000
noncomputable def prune {I : Type*} (A : Finset I) :
    MvPolynomial I ℚ →ₐ[ℚ] MvPolynomial I ℚ :=
  (MvPolynomial.rename (R := ℚ) (fun i : A => i.val)).comp
    (MvPolynomial.killCompl (R := ℚ) (f := fun i : A => i.val) Subtype.val_injective)

theorem constant_wSeries {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A : Finset I) (hw : w ∅ = 1) :
    PowerSeries.constantCoeff (wSeries w A) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold wSeries
  rw [map_sum, Finset.sum_eq_single ∅]
  · simp [gradedMonomial,squareIndex,hw]
  · intro V _ hV
    have hv : 0 ≠ V.card := by
      intro h
      exact hV (Finset.card_eq_zero.mp h.symm)
    simp [gradedMonomial,PowerSeries.coeff_monomial,hv]
  · simp

theorem map_logOf {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (g : R →+* S) (F : PowerSeries R)
    (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.map g (PowerSeries.logOf F) =
      PowerSeries.logOf (PowerSeries.map g F) := by
  have hs : PowerSeries.HasSubst (F-1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hF])
  simp only [PowerSeries.logOf_eq]
  have hm := PowerSeries.map_subst (h := g) hs (PowerSeries.log R)
  change PowerSeries.map g ((PowerSeries.log R).subst (F-1)) =
    (PowerSeries.map g (PowerSeries.log R)).subst (PowerSeries.map g (F-1)) at hm
  rw [PowerSeries.map_log,map_sub,map_one] at hm
  exact hm

theorem prune_monomial {I : Type*} [DecidableEq I]
    (A U : Finset I) (hU : U ⊆ A) (c : ℚ) :
    prune A (MvPolynomial.monomial (squareIndex U) c) =
      MvPolynomial.monomial (squareIndex U) c := by
  classical
  have hs : ↑(squareIndex U).support ⊆ Set.range (fun i : A => i.val) := by
    intro i hi
    have hm : i ∈ U := by
      have hn := Finsupp.mem_support_iff.mp hi
      rw [squareIndex_apply] at hn
      by_contra h
      simp [h] at hn
    exact ⟨⟨i,hU hm⟩,rfl⟩
  unfold prune
  rw [AlgHom.comp_apply,MvPolynomial.killCompl_monomial_eq_monomial_comapDomain_of_subset
    Subtype.val_injective c hs,MvPolynomial.rename_monomial,
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective (squareIndex U) hs]

theorem prune_wSeries {I : Type*} [DecidableEq I]
    (A : Finset I) (w : Finset I → ℚ) :
    PowerSeries.map (prune A).toRingHom (wSeries w A) = wSeries w A := by
  classical
  unfold wSeries
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro U hU
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  unfold gradedMonomial
  rw [PowerSeries.coeff_monomial]
  by_cases hn : n = U.card
  · simp only [hn,if_pos rfl]
    exact prune_monomial A U (Finset.mem_powerset.mp hU) (w U)
  · simp [hn]

theorem prune_outside_coefficient {I : Type*} [DecidableEq I]
    (A U : Finset I) (i : I) (hi : i ∈ U) (hni : i ∉ A)
    (P : MvPolynomial I ℚ) :
    (prune A P).coeff (squareIndex U) = 0 := by
  classical
  unfold prune
  rw [AlgHom.comp_apply]
  apply MvPolynomial.coeff_rename_eq_zero
  intro s hs
  exfalso
  have hz : (s.mapDomain (fun a : A => a.val)) i = 0 := by
    rw [Finsupp.mapDomain_apply]
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro a _
    have hne : a.val ≠ i := fun h => hni (h ▸ a.property)
    simp [Finsupp.single_apply,hne,Ne.symm hne]
  rw [hs,squareIndex_apply,if_pos hi] at hz
  omega

theorem log_outside_coefficient {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A U : Finset I) (hw : w ∅ = 1)
    (i : I) (hi : i ∈ U) (hni : i ∉ A) :
    squareCoeff (PowerSeries.logOf (wSeries w A)) U = 0 := by
  have h := map_logOf (prune A).toRingHom (wSeries w A) (constant_wSeries w A hw)
  rw [prune_wSeries] at h
  unfold squareCoeff
  rw [← h,PowerSeries.coeff_map]
  exact prune_outside_coefficient A U i hi hni _

theorem log_disconnected_zero {I : Type*} [DecidableEq I]
    (w : Finset I → ℚ) (A B : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty) (hd : Disjoint A B)
    (h0 : w ∅ = 1)
    (hw : ∀ U ⊆ A, ∀ V ⊆ B, w (U ∪ V) = w U*w V) :
    squareCoeff (PowerSeries.logOf (wSeries w (A ∪ B))) (A ∪ B) = 0 := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hba : b ∉ A := fun h => Finset.disjoint_left.mp hd h hb
  have hab : a ∉ B := fun h => Finset.disjoint_left.mp hd ha h
  have h1 := log_outside_coefficient w A (A ∪ B) h0 b
    (Finset.mem_union.mpr (Or.inr hb)) hba
  have h2 := log_outside_coefficient w B (A ∪ B) h0 a
    (Finset.mem_union.mpr (Or.inl ha)) hab
  rw [wSeries_factor w A B hd hw,
    Nightfall.TensorCharacterV12.Wave3.log_mul _ _
      (constant_wSeries w A h0) (constant_wSeries w B h0)]
  unfold squareCoeff at *
  rw [map_add,MvPolynomial.coeff_add,h1,h2,add_zero]

end Nightfall.TensorCharacterV12.LogSupport
