import GSPActivationRank

namespace Nightfall.GSP.Activation

open scoped BigOperators
open Nightfall.GEv6 Nightfall.GSP.AffineInformation

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def stateEquiv : (F × F × F × (I → F)) ≃ State I where
  toFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  invFun s := (s.c,s.a,s.b,s.x)
  left_inv := by rintro ⟨c,a,b,x⟩; rfl
  right_inv := by intro s; cases s; rfl

noncomputable instance : Fintype (State I) := Fintype.ofEquiv _ stateEquiv
noncomputable instance : DecidableEq (State I) := Classical.decEq _

instance : Nonempty (State I) := ⟨⟨0,0,0,fun _ => 0⟩⟩

theorem state_card : Fintype.card (State I)=2^(Fintype.card I+3) := by
  rw [←Fintype.card_congr (stateEquiv (I := I))]
  simp [Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_add]
  ring

/-- The actual finite history includes the initial record. The fixed
seed and policy are parameters. By causal_actions_congr, adding the
recorded actions leaves its fibers exactly unchanged. -/
def history (σ : I ≃ I) (head : I) (π : List F → Action) (τ : ℕ)
    (s : State I) : Fin (τ+1) → F :=
  fun t => (policyTraj σ head π s t.val).1.c

theorem history_eq_iff (σ : I ≃ I) (head : I) (π : List F → Action)
    (τ : ℕ) (s z : State I) :
    history σ head π τ s=history σ head π τ z ↔
      ∀ t≤ τ,(policyTraj σ head π s t).1.c=(policyTraj σ head π z t).1.c := by
  constructor
  · intro h t ht
    exact congrFun h ⟨t,by omega⟩
  · intro h
    funext t
    exact h t.val (by have := t.isLt; omega)

section FinitePosterior

variable {S H : Type} [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype H] [DecidableEq H]

def fiberSet (h : S → H) (y : H) : Finset S :=
  Finset.univ.filter (fun s => h s=y)

def fiberCard (h : S → H) (y : H) : ℕ := (fiberSet h y).card

theorem fiberCard_pos (h : S → H) (s : S) : 0< fiberCard h (h s) := by
  apply Finset.card_pos.mpr
  exact ⟨s,by simp [fiberSet]⟩

theorem fiberCard_eq_natCard (h : S → H) (y : H) :
    fiberCard h y=Nat.card {s : S // h s=y} := by
  let e : ↥(fiberSet h y) ≃ {s : S // h s=y} :=
    { toFun := fun s => ⟨s.val,(Finset.mem_filter.mp s.property).2⟩
      invFun := fun s => ⟨s.val,by simp [fiberSet,s.property]⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card]
  simp [fiberCard]

theorem history_mass (h : S → H) (y : H) :
    sliceMass h (uniform S) y=(fiberCard h y:ℝ)/Fintype.card S := by
  unfold sliceMass uniform fiberCard fiberSet
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

theorem posterior_uniform (h : S → H) (y : H) (hy : 0< fiberCard h y) (s : S) :
    conditionalMass h (uniform S) y s=
      if h s=y then (fiberCard h y:ℝ)⁻¹ else 0 := by
  unfold conditionalMass
  rw [history_mass]
  by_cases hs : h s=y
  · simp only [hs,if_true,uniform]
    have hN : (Fintype.card S:ℝ)≠0 := by positivity
    have hM : (fiberCard h y:ℝ)≠0 := by positivity
    field_simp [hN,hM]
  · simp [hs]

theorem posterior_entropy (h : S → H) (y : H) (hy : 0< fiberCard h y) :
    entropy (conditionalMass h (uniform S) y)=Real.log (fiberCard h y) := by
  unfold entropy
  simp_rw [posterior_uniform h y hy]
  simp only [apply_ite Real.negMulLog,Real.negMulLog_zero]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (fiberCard h y:ℝ)*Real.negMulLog ((fiberCard h y:ℝ)⁻¹)=_
  unfold Real.negMulLog
  rw [Real.log_inv]
  have hn : (fiberCard h y:ℝ)≠0 := by positivity
  field_simp [hn] <;> ring

/-- Probability of correctly guessing the entire original state from
one observed history. A uniform posterior gives exactly one correct
state in a fiber for a feasible representative decoder. -/
def posteriorSuccess (h : S → H) (guess : H → S) (y : H) : ℝ :=
  ∑ s, conditionalMass h (uniform S) y s * (if guess y=s then 1 else 0)

theorem posterior_success_eval (h : S → H) (guess : H → S) (y : H) :
    posteriorSuccess h guess y=conditionalMass h (uniform S) y (guess y) := by
  unfold posteriorSuccess
  simp [mul_ite,eq_comm]

theorem posterior_success_le (h : S → H) (guess : H → S) (y : H)
    (hy : 0< fiberCard h y) :
    posteriorSuccess h guess y≤(fiberCard h y:ℝ)⁻¹ := by
  rw [posterior_success_eval,posterior_uniform h y hy]
  split_ifs <;> first | exact le_rfl | positivity

theorem posterior_success_eq (h : S → H) (guess : H → S) (y : H)
    (hy : 0< fiberCard h y) (hg : h (guess y)=y) :
    posteriorSuccess h guess y=(fiberCard h y:ℝ)⁻¹ := by
  rw [posterior_success_eval,posterior_uniform h y hy,if_pos hg]

noncomputable def representativeGuess (h : S → H) (y : H) : S :=
  if hy : ∃ s,h s=y then Classical.choose hy else Classical.choice inferInstance

theorem representativeGuess_correct (h : S → H) (y : H)
    (hy : 0< fiberCard h y) : h (representativeGuess h y)=y := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hy
  have he : ∃ s,h s=y := ⟨s,(Finset.mem_filter.mp hs).2⟩
  simp only [representativeGuess,dif_pos he]
  exact Classical.choose_spec he

def success (h : S → H) (guess : H → S) : ℝ :=
  ∑ s,uniform S s * (if guess (h s)=s then 1 else 0)

theorem success_disintegrate (h : S → H) (guess : H → S) :
    success h guess=
      ∑ y,sliceMass h (uniform S) y*posteriorSuccess h guess y := by
  classical
  unfold success posteriorSuccess
  simp only [Finset.mul_sum,←mul_assoc,slice_times_conditional h (uniform S) (uniform_nonnegative S)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_eq_single (h s)]
  · simp [ite_mul]
  · intro y hy hne; simp [Ne.symm hne]
  · simp

/-- A bound on all feasible posterior inverse sizes is a bound for
every decoder on the complete experiment. Zero-probability histories
do not create artificial constraints. -/
theorem success_le_of_fibers (h : S → H) (guess : H → S) (p : ℝ)
    (hp : ∀ y,0< fiberCard h y → (fiberCard h y:ℝ)⁻¹≤ p) :
    success h guess≤ p := by
  rw [success_disintegrate]
  calc
    _ ≤ ∑ y,sliceMass h (uniform S) y*p := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases hpos : 0< fiberCard h y
      · exact mul_le_mul_of_nonneg_left ((posterior_success_le h guess y hpos).trans (hp y hpos))
          (slice_nonneg _ _ (uniform_nonnegative S) _)
      · have hz : fiberCard h y=0 := by omega
        simp [history_mass,hz]
    _ = p := by rw [←Finset.sum_mul,slice_mass_total,uniform_total,one_mul]

theorem success_eq_of_constant_fibers (h : S → H) (p : ℝ)
    (hp : ∀ y,0< fiberCard h y → (fiberCard h y:ℝ)⁻¹=p) :
    success h (representativeGuess h)=p := by
  rw [success_disintegrate]
  have he : (∑ y,sliceMass h (uniform S) y*posteriorSuccess h (representativeGuess h) y)=
      ∑ y,sliceMass h (uniform S) y*p := by
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hpos : 0< fiberCard h y
    · rw [posterior_success_eq h _ y hpos (representativeGuess_correct h y hpos),hp y hpos]
    · have hz : fiberCard h y=0 := by omega
      simp [history_mass,hz]
  rw [he,←Finset.sum_mul,slice_mass_total,uniform_total,one_mul]

end FinitePosterior

theorem causal_history_card (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) :
    fiberCard (history σ head π τ) (history σ head π τ z) =
      2^(Fintype.card I+2-rowMatrixRank σ head (recordedAction σ head π z) τ) := by
  rw [fiberCard_eq_natCard]
  let e : {s : State I // history σ head π τ s=history σ head π τ z} ≃
      {s : State I // ∀ t≤ τ,(policyTraj σ head π s t).1.c=
        (policyTraj σ head π z t).1.c} :=
    { toFun := fun s => ⟨s.val,(history_eq_iff σ head π τ s.val z).mp s.property⟩
      invFun := fun s => ⟨s.val,(history_eq_iff σ head π τ s.val z).mpr s.property⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [Nat.card_congr e,causal_full_card]

theorem full_posterior_entropy (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ : ℕ) (z : State I) :
    entropy (conditionalMass (history σ head π τ) (uniform (State I)) (history σ head π τ z)) =
      (Fintype.card I+2-rowMatrixRank σ head (recordedAction σ head π z) τ:ℕ) *
        Real.log 2 := by
  rw [posterior_entropy _ _ (fiberCard_pos _ _),causal_history_card,Nat.cast_pow,Real.log_pow]
  norm_num

/-- Full-state guessing converse, with the intervention bound imposed
on each actual trajectory, even when the policy is adaptive. The
reciprocal-power expression is the exact natural-exponent version of
2^(min(B,L+1,τ-1)-(L+1)). -/
theorem full_guessing_converse (σ : I ≃ I) (head : I)
    (π : List F → Action) (τ B : ℕ) (hτ : 1≤ τ)
    (hbudget : ∀ s : State I,
      (chargedU (recordedAction σ head π s) τ).card+
      (chargedG (recordedAction σ head π s) τ).card≤ B)
    (guess : (Fin (τ+1) → F) → State I) :
    success (history σ head π τ) guess ≤
      ((2:ℝ)^(Fintype.card I+1-min B (min (Fintype.card I+1) (τ-1))))⁻¹ := by
  apply success_le_of_fibers
  intro y hy
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hy
  have hys : history σ head π τ s=y := (Finset.mem_filter.mp hs).2
  rw [←hys,causal_history_card]
  obtain ⟨hrB,hrT,hrL⟩ := rank_budget σ head (recordedAction σ head π s) τ B (hbudget s)
  have he : Fintype.card I+1-min B (min (Fintype.card I+1) (τ-1))≤
      Fintype.card I+2-rowMatrixRank σ head (recordedAction σ head π s) τ := by
    omega
  rw [Nat.cast_pow]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) he

/-- Convert an open-loop word to a genuine causal policy. Its action
at a tick depends only on the length of the actual record prefix. -/
def wordPolicy (m : ℕ → Action) (h : List F) : Action := m (h.length-1)

theorem policy_history_length (σ : I ≃ I) (head : I)
    (π : List F → Action) (s : State I) (t : ℕ) :
    (policyTraj σ head π s t).2.length=t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [policyTraj,ih]

theorem wordPolicy_actions (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s : State I) (t : ℕ) :
    recordedAction σ head (wordPolicy m) s t=m t := by
  simp [recordedAction,wordPolicy,policy_history_length]

theorem wordPolicy_traj (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s : State I) (t : ℕ) :
    (policyTraj σ head (wordPolicy m) s t).1=traj σ head m s t := by
  rw [policy_fixed]
  congr 1
  funext j
  exact wordPolicy_actions σ head m s j

theorem prefix_charge (k τ : ℕ) (hk : k≤ τ) :
    (chargedU (prefixWord k) τ).card=k ∧ (chargedG (prefixWord k) τ).card=0 := by
  have hu : chargedU (prefixWord k) τ=Finset.range k := by
    ext j
    by_cases hj : j< k
    · have ht : j< τ := lt_of_lt_of_le hj hk
      simp [chargedU,prefixWord,hj,ht]
    · simp [chargedU,prefixWord,hj]
  rw [hu,Finset.card_range]
  simp [chargedG,prefixWord]

theorem recovery_charge (n τ : ℕ) (ht : n+2≤ τ) :
    (chargedU (recoveryWord n) τ).card=n ∧
      (chargedG (recoveryWord n) τ).card=1 := by
  have hu : chargedU (recoveryWord n) τ=Finset.range n := by
    ext j
    by_cases hj : j< n
    · have ht' : j< τ := by omega
      simp [chargedU,recoveryWord,hj,ht']
    · simp [chargedU,recoveryWord,hj]
  have hg : chargedG (recoveryWord n) τ={n+1} := by
    ext j
    by_cases hj : j=n+1
    · subst j
      simp [chargedG,recoveryWord,show n+1< τ by omega]
    · simp [chargedG,recoveryWord,hj,show n+1< τ by omega]
  simp [hu,hg]

/-- Attainment for every budget and duration. The two explicit words
are the actual microscopic-coordinate schedule and the complete
branch-activation schedule from the frozen manuscript. -/
theorem full_guessing_attained (n τ B : ℕ) (hn : 0< n) (hτ : 1≤ τ) :
    ∃ π : List F → Action,
      (∀ s : State (Fin n),
        (chargedU (recordedAction (cycle n hn) (cycleHead n hn) π s) τ).card+
        (chargedG (recordedAction (cycle n hn) (cycleHead n hn) π s) τ).card≤ B) ∧
      success (history (cycle n hn) (cycleHead n hn) π τ)
        (representativeGuess (history (cycle n hn) (cycleHead n hn) π τ)) =
        ((2:ℝ)^(n+1-min B (min (n+1) (τ-1))))⁻¹ := by
  let k := min B (min (n+1) (τ-1))
  have hkB : k≤ B := by dsimp [k]; omega
  have hkT : k≤ τ-1 := by dsimp [k]; omega
  have hkL : k≤ n+1 := by dsimp [k]; omega
  by_cases hk : k≤ n
  · let m := prefixWord k
    let π := wordPolicy m
    refine ⟨π,?_,?_⟩
    · intro s
      have he : recordedAction (cycle n hn) (cycleHead n hn) π s=m := by
        funext t; exact wordPolicy_actions _ _ _ _ _
      rw [he,(prefix_charge k τ (by omega)).1,(prefix_charge k τ (by omega)).2]
      omega
    · apply success_eq_of_constant_fibers
      intro y hy
      obtain ⟨z,hz⟩ := Finset.card_pos.mp hy
      have hz' := (Finset.mem_filter.mp hz).2
      rw [←hz',fiberCard_eq_natCard]
      let e : {s : State (Fin n) // history (cycle n hn) (cycleHead n hn) π τ s=
        history (cycle n hn) (cycleHead n hn) π τ z} ≃
        {s : State (Fin n) // ∀ t≤ τ,(policyTraj (cycle n hn) (cycleHead n hn) π s t).1.c=
          (policyTraj (cycle n hn) (cycleHead n hn) π z t).1.c} :=
        { toFun := fun s => ⟨s.val,(history_eq_iff _ _ _ _ _ _).mp s.property⟩
          invFun := fun s => ⟨s.val,(history_eq_iff _ _ _ _ _ _).mpr s.property⟩
          left_inv := by intro s; rfl
          right_inv := by intro s; rfl }
      have he : recordedAction (cycle n hn) (cycleHead n hn) π z=m := by
        funext t; exact wordPolicy_actions _ _ _ _ _
      rw [Nat.card_congr e,causal_passive_card _ _ _ _ _ hτ (by rw [he]; simp [m,prefixWord]),
        he,cyclic_prefix_attainment n hn τ k hkT hk,Fintype.card_fin,Nat.cast_pow]
      congr 2
      omega
  · have hke : k=n+1 := by omega
    have ht : n+2≤ τ := by omega
    let m := recoveryWord n
    let π := wordPolicy m
    refine ⟨π,?_,?_⟩
    · intro s
      have he : recordedAction (cycle n hn) (cycleHead n hn) π s=m := by
        funext t; exact wordPolicy_actions _ _ _ _ _
      rw [he,(recovery_charge n τ ht).1,(recovery_charge n τ ht).2]
      omega
    · apply success_eq_of_constant_fibers
      intro y hy
      obtain ⟨z,hz⟩ := Finset.card_pos.mp hy
      have hz' := (Finset.mem_filter.mp hz).2
      have he : fiberSet (history (cycle n hn) (cycleHead n hn) π τ) y={z} := by
        ext s
        constructor
        · intro hs
          have hs' := (Finset.mem_filter.mp hs).2
          have h := (history_eq_iff _ _ _ _ s z).mp (hs'.trans hz'.symm)
          apply Finset.mem_singleton.mpr
          apply cyclic_full_recovery n hn
          intro t ht'
          have hh := h t (le_trans ht' ht)
          simpa only [π,wordPolicy_traj] using hh
        · intro hs
          have hs' := Finset.mem_singleton.mp hs
          subst s
          exact hz
      change ((fiberCard (history (cycle n hn) (cycleHead n hn) π τ) y:ℕ):ℝ)⁻¹ = ((2:ℝ)^(n+1-k))⁻¹
      simp [fiberCard,he,hke]

/-- A single manuscript-level optimum statement for the full-state
guessing part of Theorem 8.4: upper bound for every admissible policy
and decoder, with simultaneous attainment of the same bound. -/
theorem full_state_optimum (n τ B : ℕ) (hn : 0< n) (hτ : 1≤ τ) :
    let σ := cycle n hn
    let head := cycleHead n hn
    let p := ((2:ℝ)^(n+1-min B (min (n+1) (τ-1))))⁻¹
    (∀ (π : List F → Action),
      (∀ s : State (Fin n),
        (chargedU (recordedAction σ head π s) τ).card+
        (chargedG (recordedAction σ head π s) τ).card≤ B) →
      ∀ guess : (Fin (τ+1)→F) → State (Fin n),
        success (history σ head π τ) guess≤ p) ∧
    (∃ (π : List F → Action) (guess : (Fin (τ+1)→F) → State (Fin n)),
      (∀ s : State (Fin n),
        (chargedU (recordedAction σ head π s) τ).card+
        (chargedG (recordedAction σ head π s) τ).card≤ B) ∧
      success (history σ head π τ) guess=p) := by
  dsimp only
  constructor
  · intro π hb guess
    simpa only [Fintype.card_fin] using
      full_guessing_converse (cycle n hn) (cycleHead n hn) π τ B hτ hb guess
  · obtain ⟨π,hb,hp⟩ := full_guessing_attained n τ B hn hτ
    exact ⟨π,representativeGuess (history (cycle n hn) (cycleHead n hn) π τ),hb,hp⟩

/-- The closed-form optimum equals one precisely at the resource
threshold. This lemma also handles the microscopic optimum by setting
m to the number of initially unresolved bits. -/
theorem activation_optimum_eq_one (m τ B : ℕ) :
    ((2:ℝ)^(m-min B (min m (τ-1))))⁻¹=1 ↔ m≤ B ∧ m≤ τ-1 := by
  constructor
  · intro h
    by_contra hn
    have hk : 1≤ m-min B (min m (τ-1)) := by omega
    have hp : (2:ℝ)^1≤(2:ℝ)^(m-min B (min m (τ-1))) :=
      pow_le_pow_right₀ (by norm_num) hk
    have hq : ((2:ℝ)^(m-min B (min m (τ-1))))⁻¹≤((2:ℝ)^1)⁻¹ :=
      inv_anti₀ (by positivity) hp
    rw [h] at hq
    norm_num at hq
  · rintro ⟨hB,hT⟩
    have hk : m-min B (min m (τ-1))=0 := by omega
    simp [hk]

theorem full_state_recovery_threshold (n τ B : ℕ) (hn : 0< n) (hτ : 1≤ τ) :
    let σ := cycle n hn
    let head := cycleHead n hn
    (∃ (π : List F → Action) (guess : (Fin (τ+1)→F) → State (Fin n)),
      (∀ s : State (Fin n),
        (chargedU (recordedAction σ head π s) τ).card+
        (chargedG (recordedAction σ head π s) τ).card≤ B) ∧
      success (history σ head π τ) guess=1) ↔
      n+1≤ B ∧ n+2≤ τ := by
  dsimp only
  constructor
  · rintro ⟨π,guess,hb,hs⟩
    have hu := (full_state_optimum n τ B hn hτ).1 π hb guess
    rw [hs] at hu
    have hp : ((2:ℝ)^(n+1-min B (min (n+1) (τ-1))))⁻¹≤1 := by
      calc
        _ ≤ (1:ℝ)⁻¹ := inv_anti₀ (by norm_num) (one_le_pow₀ (by norm_num))
        _ = 1 := inv_one
    have he := (activation_optimum_eq_one (n+1) τ B).mp (le_antisymm hp hu)
    omega
  · rintro ⟨hB,hT⟩
    obtain ⟨π,guess,hb,hs⟩ := (full_state_optimum n τ B hn hτ).2
    rw [(activation_optimum_eq_one (n+1) τ B).mpr ⟨hB,by omega⟩] at hs
    exact ⟨π,guess,hb,hs⟩

end

end Nightfall.GSP.Activation
