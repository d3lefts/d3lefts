import GSPActivationMarginals

namespace Nightfall.GSP.Activation

open Nightfall.GEv6 Nightfall.GSP.AffineInformation
open scoped BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The unresolved branch bit in the passive interface is genuinely a
two-element fiber for each feasible microscopic value. -/
theorem passive_branch_card (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (hτ : 1≤τ) (z : State I)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0)
    (x : I→F)
    (hx : x∈targetSet (history σ head π τ) State.x (history σ head π τ z)) :
    (jointFiberSet (history σ head π τ) State.x (history σ head π τ z) x).card=2 := by
  let h := history σ head π τ
  let S := useful σ head (recordedAction σ head π z) τ
  obtain ⟨s,hs,hx'⟩ := (targetSet_mem h State.x (h z) x).mp hx
  have hp := (causal_passive_support σ head π s z τ hτ hg).mp
    ((history_eq_iff σ head π τ s z).mp hs)
  have hxfix : ∀ i∈S,x i=z.x i := by
    intro i hi
    rw [←hx']
    exact hp.2.2 i hi
  rw [jointFiber_card]
  let e : F ≃ {s : State I // h s=h z ∧ s.x=x} :=
    { toFun := fun a =>
        ⟨⟨z.c,a,z.a+z.b-a,x⟩,⟨
          (history_eq_iff _ _ _ _ _ _).mpr
            ((causal_passive_support σ head π _ z τ hτ hg).mpr
              ⟨rfl,by ring,hxfix⟩),rfl⟩⟩
      invFun := fun s => s.val.a
      left_inv := by intro a; rfl
      right_inv := by
        intro s
        apply Subtype.ext
        have hh := (causal_passive_support σ head π s.val z τ hτ hg).mp
          ((history_eq_iff _ _ _ _ _ _).mp s.property.1)
        apply State.ext
        · exact hh.1.symm
        · rfl
        · have he := hh.2.1
          linear_combination -he
        · exact s.property.2.symm }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]

theorem passive_history_card (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (hτ : 1≤τ) (z : State I)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) :
    fiberCard (history σ head π τ) (history σ head π τ z)=
      2^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card+1) := by
  rw [fiberCard_eq_natCard]
  let e : {s : State I // history σ head π τ s=history σ head π τ z} ≃
      {s : State I // ∀ t≤τ,(policyTraj σ head π s t).1.c=
        (policyTraj σ head π z t).1.c} :=
    { toFun := fun s => ⟨s.val,(history_eq_iff _ _ _ _ _ _).mp s.property⟩
      invFun := fun s => ⟨s.val,(history_eq_iff _ _ _ _ _ _).mpr s.property⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [Nat.card_congr e,causal_passive_card σ head π z τ hτ hg]

/-- Exact uniform microscopic posterior, including cardinality and
support shape on the actual single causal trajectory. -/
theorem passive_micro_uniform (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (hτ : 1≤τ) (z : State I)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) :
    (∀ x,sliceMass State.x (conditionalMass (history σ head π τ)
      (uniform (State I)) (history σ head π τ z)) x=
      if x∈targetSet (history σ head π τ) State.x (history σ head π τ z)
      then ((2:ℝ)^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card))⁻¹
      else 0) ∧
    (targetSet (history σ head π τ) State.x (history σ head π τ z)).card=
      2^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card) := by
  let h := history σ head π τ
  let S := targetSet h State.x (h z)
  obtain ⟨hu,hc⟩ := projected_uniform h State.x (h z) (fiberCard_pos h z) 2
    (by decide) (passive_branch_card σ head π τ hτ z hg)
  rw [passive_history_card σ head π τ hτ z hg,pow_succ] at hc
  have he : S.card=2^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card) := by
    change S.card*2=2^(Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card)*2 at hc
    omega
  refine ⟨?_,he⟩
  intro x
  rw [hu x,he,Nat.cast_pow]
  norm_num

theorem passive_micro_support_shape (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (hτ : 1≤τ) (z : State I)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) (x : I→F) :
    x∈targetSet (history σ head π τ) State.x (history σ head π τ z) ↔
      ∀ i∈useful σ head (recordedAction σ head π z) τ,x i=z.x i := by
  rw [targetSet_mem]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ((causal_passive_support σ head π s z τ hτ hg).mp
      ((history_eq_iff _ _ _ _ _ _).mp hs)).2.2
  · intro hx
    let s : State I := ⟨z.c,z.a,z.b,x⟩
    exact ⟨s,(history_eq_iff _ _ _ _ _ _).mpr
      ((causal_passive_support σ head π s z τ hτ hg).mpr ⟨rfl,rfl,hx⟩),rfl⟩

theorem passive_micro_entropy (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (hτ : 1≤τ) (z : State I)
    (hg : ∀ t<τ,(recordedAction σ head π z t).g=0) :
    entropy (sliceMass State.x (conditionalMass (history σ head π τ)
      (uniform (State I)) (history σ head π τ z))) =
      (Fintype.card I-(useful σ head (recordedAction σ head π z) τ).card:ℕ)*Real.log 2 := by
  obtain ⟨hu,hc⟩ := passive_micro_uniform σ head π τ hτ z hg
  let S := targetSet (history σ head π τ) State.x (history σ head π τ z)
  have hs : 0<S.card := Finset.card_pos.mpr ⟨z.x,
    (targetSet_mem _ _ _ _).mpr ⟨z,rfl,rfl⟩⟩
  have he : sliceMass State.x (conditionalMass (history σ head π τ)
      (uniform (State I)) (history σ head π τ z)) =
      fun x => if x∈S then (S.card:ℝ)⁻¹ else 0 := by
    funext x
    rw [hu x,hc,Nat.cast_pow]
    norm_num
  rw [he,entropy_on_uniform_support S hs,hc,Nat.cast_pow,Real.log_pow]
  norm_num

/-- Converse for the actual guessing experiment in Theorem 8.3.
The budget counts commands, and the horizon excludes the last command
whose consequence has not reached the observed center. -/
theorem micro_guessing_converse (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ B : ℕ) (hτ : 1≤τ)
    (hg : ∀ s : State I,∀ t<τ,(recordedAction σ head π s t).g=0)
    (hbudget : ∀ s : State I,(chargedU (recordedAction σ head π s) τ).card≤B)
    (guess : (Fin (τ+1)→F) → (I→F)) :
    targetSuccess (history σ head π τ) State.x guess≤
      ((2:ℝ)^(Fintype.card I-min B (min (Fintype.card I) (τ-1))))⁻¹ := by
  let h := history σ head π τ
  let p := ((2:ℝ)^(Fintype.card I-min B (min (Fintype.card I) (τ-1))))⁻¹
  rw [target_success_disintegrate]
  calc
    _ ≤ ∑ y,sliceMass h (uniform (State I)) y*p := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases hpos : 0<fiberCard h y
      · obtain ⟨s,hs⟩ := Finset.card_pos.mp hpos
        have he : h s=y := (Finset.mem_filter.mp hs).2
        rw [←he]
        apply mul_le_mul_of_nonneg_left _ (slice_nonneg _ _ (uniform_nonnegative _) _)
        have hu := (passive_micro_uniform σ head π τ hτ s (hg s)).1
        rw [hu]
        by_cases hs' : guess (h s)∈targetSet h State.x (h s)
        · rw [if_pos hs']
          have hB := useful_card_le_commands σ head (recordedAction σ head π s) τ
          have hT := useful_card_le_horizon σ head (recordedAction σ head π s) τ
          have hL := Finset.card_le_univ (useful σ head (recordedAction σ head π s) τ)
          have hb := hbudget s
          change (useful σ head (recordedAction σ head π s) τ).card≤
            (chargedU (recordedAction σ head π s) τ).card at hB
          have hpow : Fintype.card I-min B (min (Fintype.card I) (τ-1))≤
            Fintype.card I-(useful σ head (recordedAction σ head π s) τ).card := by omega
          unfold p
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hpow
        · rw [if_neg hs']
          unfold p
          positivity
      · have hz : fiberCard h y=0 := by omega
        simp [history_mass,hz]
    _ = p := by rw [←Finset.sum_mul,slice_mass_total,uniform_total,one_mul]

/-- Explicit attainment for every microscopic budget and horizon.
The guess is the microscopic part of a feasible history representative;
it is not given the actual input state. -/
theorem micro_guessing_attained (n τ B : ℕ) (hn : 0<n) (hτ : 1≤τ) :
    ∃ π : List F → Action,
      (∀ s : State (Fin n),∀ t<τ,(recordedAction (cycle n hn) (cycleHead n hn) π s t).g=0) ∧
      (∀ s : State (Fin n),(chargedU (recordedAction (cycle n hn) (cycleHead n hn) π s) τ).card≤B) ∧
      targetSuccess (history (cycle n hn) (cycleHead n hn) π τ) State.x
        (fun y => (representativeGuess (history (cycle n hn) (cycleHead n hn) π τ) y).x)=
        ((2:ℝ)^(n-min B (min n (τ-1))))⁻¹ := by
  let k := min B (min n (τ-1))
  have hkB : k≤B := by dsimp [k]; omega
  have hkL : k≤n := by dsimp [k]; omega
  have hkT : k≤τ-1 := by dsimp [k]; omega
  let m := prefixWord k
  let π := wordPolicy m
  let h := history (cycle n hn) (cycleHead n hn) π τ
  have hm : ∀ s : State (Fin n),recordedAction (cycle n hn) (cycleHead n hn) π s=m := by
    intro s; funext t; exact wordPolicy_actions _ _ _ _ _
  have hg : ∀ s : State (Fin n),∀ t<τ,(recordedAction (cycle n hn) (cycleHead n hn) π s t).g=0 := by
    intro s t ht; rw [hm]; rfl
  refine ⟨π,hg,?_,?_⟩
  · intro s
    rw [hm,(prefix_charge k τ (by omega)).1]
    exact hkB
  · rw [target_success_disintegrate]
    have he : (∑ y,sliceMass h (uniform (State (Fin n))) y*
      sliceMass State.x (conditionalMass h (uniform (State (Fin n))) y)
        (representativeGuess h y).x)=
      ∑ y,sliceMass h (uniform (State (Fin n))) y*((2:ℝ)^(n-k))⁻¹ := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hp : 0<fiberCard h y
      · let z := representativeGuess h y
        have hz : h z=y := representativeGuess_correct h y hp
        have hx : z.x∈targetSet h State.x (h z) :=
          (targetSet_mem h State.x (h z) z.x).mpr ⟨z,rfl,rfl⟩
        have hu := (passive_micro_uniform (cycle n hn) (cycleHead n hn) π τ hτ z (hg z)).1 z.x
        rw [if_pos hx,hm,cyclic_prefix_attainment n hn τ k hkT hkL,Fintype.card_fin] at hu
        congr 1
        change sliceMass State.x (conditionalMass h (uniform (State (Fin n))) y) z.x=_
        rw [←hz]
        exact hu
      · have hz : fiberCard h y=0 := by omega
        simp [history_mass,hz]
    rw [he,←Finset.sum_mul,slice_mass_total,uniform_total,one_mul]

end

end Nightfall.GSP.Activation
