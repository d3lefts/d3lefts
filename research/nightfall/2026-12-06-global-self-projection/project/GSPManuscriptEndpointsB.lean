import GSPManuscriptStatementsB
import GSPManuscriptEndpointsA

namespace Nightfall.GSP.Manuscript
open scoped BigOperators
open Nightfall.GEv6
open Nightfall.GSP.Linear Nightfall.GSP.Predictive
open Nightfall.GSP.Information Nightfall.GSP.AffineInformation

noncomputable section

section LinearMemory
variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, FiniteDimensional K (X i)] [FiniteDimensional K (Plant X)]
variable {A : Type}

theorem field_card_gt_one : 1 < Fintype.card K := by
  classical
  let e : Bool → K := fun b => if b then 1 else 0
  have he : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp [e] at h ⊢
  have hc := Fintype.card_le_of_injective e he
  simp at hc
  omega

/-- Use precisely the same generic dual basis as the proved dual_card
theorem, outside dependent local instance synthesis. -/
noncomputable def finiteDualAlphabet {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] : Fintype (Y →ₗ[K] K) :=
  Fintype.ofEquiv (Fin (Module.finrank K Y) → K)
    (Module.finBasis K Y).dualBasis.equivFun.symm.toEquiv

theorem strong_widths_iff (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) (b : I → ℕ) :
    StrongWidths C M offset b ↔ ∀ i, Module.finrank K (leastRows C M i) ≤ b i := by
  classical
  constructor
  · rintro ⟨Z,inst,e,he,hb⟩ i
    letI := inst
    exact (Nat.pow_le_pow_iff_right (field_card_gt_one (K := K))).mp
      ((strong_alphabet_lower C M offset e he i).trans (hb i))
  · intro h
    let Z := fun i => leastRows C M i →ₗ[K] K
    letI : ∀ i,Fintype (Z i) := fun i =>
      finiteDualAlphabet (K := K) (Y := ↥(leastRows C M i))
    refine ⟨Z,inferInstance,fun i => rowEvalMap (leastRows C M i),
      strong_linear_attainment C M offset,?_⟩
    intro i
    have hc := dual_card (K := K) (Y := ↥(leastRows C M i))
    rw [Nat.card_eq_fintype_card] at hc
    change Fintype.card (Z i) ≤ _
    rw [show Fintype.card (Z i) = _ from hc]
    exact (Nat.pow_le_pow_iff_right (field_card_gt_one (K := K))).mpr (h i)

theorem local_minimum_31 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) :
    LocalMinimum31 C M offset := by
  classical
  dsimp only [LocalMinimum31]
  refine ⟨?_,strong_linear_attainment C M offset,?_,strong_widths_iff C M offset,?_,?_,?_,?_⟩
  · intro Z _ e he i
    exact strong_alphabet_lower C M offset e he i
  · intro i
    exact dual_card (K := K) (Y := ↥(leastRows C M i))
  · constructor
    · exact ⟨_,(strong_widths_iff C M offset _).mpr (fun _ => le_rfl),rfl⟩
    · rintro w ⟨b,hb,rfl⟩
      exact Finset.sum_le_sum (fun i _ => (strong_widths_iff C M offset b).mp hb i)
  · constructor
    · rintro ⟨b,hb,h⟩
      exact lt_of_le_of_lt (Finset.sum_le_sum
        (fun i _ => (strong_widths_iff C M offset b).mp hb i)) h
    · intro h
      exact ⟨_,(strong_widths_iff C M offset _).mpr (fun _ => le_rfl),h⟩
  · intro a i x
    simp only [networkStep,map_add,map_sum,blockReduced_eval]
  · intro a i j h
    ext z f
    simp [blockReduced,h] <;> exact map_zero z

theorem three_tier_memory_36 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X) :
    ThreeTierMemory36 C M offset := by
  classical
  dsimp only [ThreeTierMemory36]
  refine ⟨?_,?_,dual_card (K := K) (Y := ↥(predictRows C M)),fun i => dual_card (K := K) (Y := ↥(localRows C M i)),
    localRows_le_strong C M,central_attainment C M offset,?_⟩
  · intro Z _ e hs predict h
    exact central_alphabet_minimum C M offset e hs predict h
  · intro Z _ e hs predict h i
    exact weak_alphabet_minimum C M offset e hs predict h i
  · let r := fun i z => Classical.choose (rowEvalMap_surjective (localRows C M i) z)
    have hr : ∀ i z,rowEvalMap (localRows C M i) (r i z)=z :=
      fun i z => Classical.choose_spec (rowEvalMap_surjective (localRows C M i) z)
    exact ⟨r,hr,weak_linear_realization C M offset r hr⟩

variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

theorem information_decomposition_37 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    InformationDecomposition37 C M offset := by
  have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast field_card_gt_one (K := K)
  have hlog := ne_of_gt (Real.log_pos hq)
  dsimp only [InformationDecomposition37]
  rw [predictive_uniform_rank_wyner C M offset,mul_div_cancel_right₀ _ hlog]
  refine ⟨rfl,?_⟩
  rw [Finset.sum_sub_distrib]
  ring

theorem nonuniform_information_71 (C : DualTuple K X)
    (M : A → (i j : I) → X j →ₗ[K] X i) (offset : A → Plant X)
    [Fintype (predictRows C M →ₗ[K] K)] [DecidableEq (predictRows C M →ₗ[K] K)]
    [∀ i,Fintype (localRows C M i →ₗ[K] K)]
    [∀ i,DecidableEq (localRows C M i →ₗ[K] K)] :
    NonuniformInformation71 C M offset := by
  classical
  intro p hp hp1
  dsimp only
  obtain ⟨f,hf⟩ := exists_central_factor C M offset
  let z := fun x : Plant X => fun i => rowEvalMap (localRows C M i) (x i)
  let y := rowEvalMap (predictRows C M)
  let q := prodMass p
  have hfactor : f ∘ z = (y : Plant X → _) := funext hf
  have hq : ∀ x, 0 ≤ q x := fun x => Finset.prod_nonneg (fun i _ => hp i (x i))
  have h := conditional_label_entropy z f q hq
  rw [hfactor] at h
  have hz : entropy (sliceMass z q) =
      ∑ i,entropy (sliceMass (rowEvalMap (localRows C M i)) (p i)) := by
    change entropy (sliceMass (fun x i => rowEvalMap (localRows C M i) (x i)) (prodMass p))=_
    rw [separate_label_law,entropy_product]
    · intro i a; exact slice_nonneg _ _ (hp i) a
    · intro i; rw [slice_mass_total,hp1]
  rw [hz] at h
  exact ⟨(predictive_nonuniform_wyner C M offset p hp hp1).trans h.symm,h⟩

end LinearMemory

theorem local_minimum_31_claim : LocalMinimum31Claim := by
  intro K I _ _ _ _ X _ _ _ _ A C M offset 
  exact local_minimum_31 C M offset

theorem three_tier_memory_36_claim : ThreeTierMemory36Claim := by
  intro K I _ _ _ _ X _ _ _ _ A C M offset 
  exact three_tier_memory_36 C M offset

theorem information_decomposition_37_claim : InformationDecomposition37Claim := by
  intro K I _ _ _ _ X _ _ _ _ _ _ A C M offset _ _ _ _
  exact information_decomposition_37 C M offset

theorem nonuniform_information_71_claim : NonuniformInformation71Claim := by
  intro K I _ _ _ _ X _ _ _ _ _ _ A C M offset _ _ _ _
  exact nonuniform_information_71 C M offset

open Nightfall.GSP.Activation

theorem cyclic_transcript_83 : CyclicTranscript83 := by
  classical
  intro n hn τ π z
  dsimp only
  constructor
  · unfold useful
    rw [Finset.image_image]
    apply Finset.image_congr
    intro t ht
    exact cycle_orbit_val n hn t
  · intro s hs t ht
    exact causal_actions_congr _ _ π s z τ
      ((history_eq_iff _ _ π τ s z).mp hs) t ht

theorem single_trajectory_83 : SingleTrajectory83 := by
  classical
  intro n τ B hn hτ
  dsimp only
  refine ⟨?_,?_,microscopic_optimum n τ B hn hτ,microscopic_recovery_threshold n τ B hn hτ⟩
  · intro π z hg
    have hc := passive_history_card (cycle n hn) (cycleHead n hn) π τ hτ z hg
    rw [Fintype.card_fin] at hc
    obtain ⟨hu,hs⟩ := passive_micro_uniform (cycle n hn) (cycleHead n hn) π τ hτ z hg
    rw [Fintype.card_fin] at hu hs
    refine ⟨?_,hs,?_,hc,?_⟩
    · intro x
      rw [hu x]
      simp only [passive_micro_support_shape (cycle n hn) (cycleHead n hn) π τ hτ z hg x]
    · intro s
      rw [posterior_uniform _ _ (fiberCard_pos _ z),hc,Nat.cast_pow]
      norm_num
    · have h := passive_micro_bits (cycle n hn) (cycleHead n hn) π τ hτ z hg
      rw [Fintype.card_fin,usefulAt_history] at h
      exact h
  · intro R _ π p hp hp1 hg
    rw [passive_seed_information_average (cycle n hn) (cycleHead n hn) π τ hτ p hg]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem full_trajectory_84 : FullTrajectory84 := by
  classical
  intro n τ B hn hτ
  dsimp only
  refine ⟨?_,?_,full_state_optimum n τ B hn hτ,
    full_state_recovery_threshold n τ B hn hτ,?_⟩
  · intro π z
    have hc := causal_history_card (cycle n hn) (cycleHead n hn) π τ z
    rw [Fintype.card_fin] at hc
    change _ = 2^(n+2-Module.finrank Activation.F (LinearMap.range
      (Dmap (cycle n hn) (cycleHead n hn) (recordedAction (cycle n hn) (cycleHead n hn) π z) τ))) at hc
    refine ⟨?_,?_,hc,?_,?_,?_⟩
    · intro s
      rw [history_eq_iff,causal_fiber_iff,kernel_iff_rows]
    · intro s
      rw [posterior_uniform _ _ (fiberCard_pos _ z),hc,Nat.cast_pow]
      norm_num
    · simpa only [Fintype.card_fin,rowMatrixRank] using
        full_posterior_bits (cycle n hn) (cycleHead n hn) π τ z
    · have h := full_micro_posterior_bits (cycle n hn) (cycleHead n hn) π τ z
      rw [Fintype.card_fin] at h
      exact h
    · intro x hx
      exact full_branch_posterior_bits (cycle n hn) (cycleHead n hn) π τ z x hx
  · intro R _ π p hp hp1
    rw [full_seed_information_average (cycle n hn) (cycleHead n hn) π τ p hp1]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))
  · intro ht
    have h := recovery_charge n τ ht
    refine ⟨h.1,h.2,?_⟩
    intro x y he
    apply cyclic_full_recovery n hn
    intro t h'
    have hh := (history_eq_iff (cycle n hn) (cycleHead n hn)
      (wordPolicy (recoveryWord n)) τ x y).mp he t (h'.trans ht)
    simpa only [wordPolicy_traj] using hh

end
end Nightfall.GSP.Manuscript
