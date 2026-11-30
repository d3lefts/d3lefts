import CausalObservationGuarded

/-! Actual stopping policy for a light guarded section. The termination
measure is the cardinality of the released unread set, and the cost
recursion uses the unnormalized mixture posterior of Paper VI. -/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

def exits (P : Θ → ι → α → ℝ) (τ : ℝ) :
    Posterior ι α Θ → DTree ι α → Prop
  | s, .leaf _ _ => risk P s ≤ τ*mass s
  | s, .node j next => ∀ b, exits P τ (child P s j b) (next b)

def releasedTree (P : Θ → ι → α → ℝ) (R : Finset ι) :
    Posterior ι α Θ → DTree ι α → Prop
  | _, .leaf _ _ => True
  | s, .node j next => j ∈ R ∧ j ∉ s.read ∧
      ∀ b, releasedTree P R (child P s j b) (next b)

noncomputable def expectedReads (P : Θ → ι → α → ℝ) :
    Posterior ι α Θ → DTree ι α → ℝ
  | _, .leaf _ _ => 0
  | s, .node j next =>
      mass s + ∑ b, expectedReads P (child P s j b) (next b)

theorem expectedReads_eq (P : Θ → ι → α → ℝ)
    (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (s : Posterior ι α Θ) (tree : DTree ι α) (ht : legal P s tree) :
    expectedReads P s tree = Ex P s.weight (fun x => (tree.queries x : ℝ)) := by
  induction tree generalizing s with
  | leaf c bad => simp [expectedReads,DTree.queries,Ex,pexp]
  | node j next ih =>
      obtain ⟨hj,hnext⟩ := ht
      have hinv : ∀ b x c, (next b).queries (Function.update x j c) = (next b).queries x := by
        intro b x c
        have haux : ∀ (z : Posterior ι α Θ) (t : DTree ι α),
            legal P z t → ∀ i ∈ z.read, ∀ y a,
              t.queries (Function.update y i a) = t.queries y := by
          intro z t
          induction t generalizing z with
          | leaf v bad => intro _ i hi y a; rfl
          | node k ts it =>
              intro ht i hi y a
              obtain ⟨hk,hkchild⟩ := ht
              have hne : k ≠ i := fun he => hk (he.symm ▸ hi)
              simp only [DTree.queries,Function.update_of_ne hne]
              rw [it (y k) _ (hkchild (y k)) i (Finset.mem_insert_of_mem hi)]
        exact haux _ _ (hnext b) j (Finset.mem_insert_self j s.read) x c
      have hs := Ex_split P hP1 s.weight j
        (fun b x => ((next b).queries x : ℝ))
        (fun b x c => by rw [hinv])
      change mass s + (∑ b, expectedReads P (child P s j b) (next b)) = _
      simp_rw [ih _ _ (hnext _)]
      change mass s + (∑ b, Ex P (upd P s.weight j b) (fun x => ((next b).queries x : ℝ))) = _
      rw [← hs]
      have he : Ex P s.weight (fun x => ((DTree.node j next).queries x : ℝ)) =
          Ex P s.weight (fun x => ((next (x j)).queries x : ℝ)) + mass s := by
        unfold Ex pexp mass Vs
        simp only [DTree.queries,Nat.cast_add,Nat.cast_one,mul_add,Finset.sum_add_distrib,
          mul_one,sum_prodMass _ (hP1 _)]
        ring
      rw [he]
      ring

theorem exits_frontier_risk (P : Θ → ι → α → ℝ)
    (hP1 : ∀ θ i, ∑ a, P θ i a = 1) (τ : ℝ)
    (s : Posterior ι α Θ) (tree : DTree ι α) (h : exits P τ s tree) :
    frontier P (risk P) s tree ≤ τ*mass s := by
  induction tree generalizing s with
  | leaf c bad => exact h
  | node j next ih =>
      change (∑ b, frontier P (risk P) (child P s j b) (next b)) ≤ _
      calc
        _ ≤ ∑ b, τ*mass (child P s j b) := Finset.sum_le_sum fun b _ => ih _ _ (h b)
        _ = τ*mass s := by
          rw [← Finset.mul_sum]
          congr 1
          exact Vs_upd_sum P hP1 s.weight j

/-- Post-prepass guarded stage: finite legal tree, conditional mean
at every leaf, posterior variance at most tau, and exact one-potential
expected-count charge. No given good-query premise. -/
theorem light_stop_tree (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ) :
    ∀ (fuel : ℕ) (s : Posterior ι α Θ), (R \ s.read).card ≤ fuel →
      LightState R A τ s →
      ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
        (∀ x, t.queries x ≤ fuel) ∧
        (τ/A^2)*expectedReads P s t +
          frontier P (entropyCost P) s t ≤ entropyCost P s := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro s hf hs
      have hgood : risk P s ≤ τ*mass s := by
        by_contra! h
        obtain ⟨hv,D,hD,hcap,hlight,hzero⟩ := hs
        obtain ⟨j,hj,_⟩ := light_posterior_information_query P hP0 hP1
          s.weight hv s.target D hD A τ hA hτ hcap hlight (R \ s.read) hzero h
        have hcard : (R \ s.read).card = 0 := Nat.eq_zero_of_le_zero hf
        have hempty : R \ s.read = ∅ := Finset.card_eq_zero.mp hcard
        simp [hempty] at hj
      exact ⟨.leaf (mmean P s.weight s.target) false,rfl,True.intro,hgood,
        fun _ => by simp [DTree.queries],by simp [expectedReads,frontier]⟩
  | succ n ih =>
      intro s hf hs
      by_cases hgood : risk P s ≤ τ*mass s
      · exact ⟨.leaf (mmean P s.weight s.target) false,rfl,True.intro,hgood,
          fun _ => by simp [DTree.queries],by simp [expectedReads,frontier]⟩
      · obtain ⟨hv,D,hD,hcap,hlight,hzero⟩ := hs
        obtain ⟨j,hj,hgain⟩ := light_posterior_information_query P hP0 hP1
          s.weight hv s.target D hD A τ hA hτ hcap hlight (R \ s.read) hzero (lt_of_not_ge hgood)
        have hjR := (Finset.mem_sdiff.mp hj).1
        have hjB := (Finset.mem_sdiff.mp hj).2
        have hcard (b : α) : (R \ (child P s j b).read).card ≤ n := by
          change (R \ insert j s.read).card ≤ n
          rw [Finset.sdiff_insert,Finset.card_erase_of_mem hj]
          omega
        have hs0 : LightState R A τ s := ⟨hv,D,hD,hcap,hlight,hzero⟩
        choose trees ht using fun b =>
          ih (child P s j b) (hcard b) (lightState_pres P hP0 R A τ hA hτ s hs0 j b)
        refine ⟨.node j trees,⟨hjB,fun b => (ht b).1⟩,
          ⟨hjR,hjB,fun b => (ht b).2.1⟩,fun b => (ht b).2.2.1,?_,?_⟩
        · intro x
          have hb := (ht (x j)).2.2.2.1 x
          simp only [DTree.queries]
          omega
        · have hk : (∑ b, (τ/A^2)*expectedReads P (child P s j b) (trees b) +
              frontier P (entropyCost P) (child P s j b) (trees b)) ≤
              ∑ b, entropyCost P (child P s j b) :=
            Finset.sum_le_sum fun b _ => (ht b).2.2.2.2
          rw [Finset.sum_add_distrib,← Finset.mul_sum] at hk
          have hc := info_chain_total P hP0 hP1 s.read j hjB s.weight hv
          change (τ/A^2)*(mass s + ∑ b, expectedReads P (child P s j b) (trees b)) +
            ∑ b, frontier P (entropyCost P) (child P s j b) (trees b) ≤ entropyCost P s
          change (∑ b, entropyCost P (child P s j b)) + informationGain P s.weight j = entropyCost P s at hc
          change (τ/A^2)*mass s < informationGain P s.weight j at hgain
          nlinarith only [hk,hc,hgain]

/-- Exact unconditional source risk and count following the prepass. -/
theorem light_stop_terminal (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : LightState R A τ s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      (∀ x, t.queries x ≤ (R \ s.read).card) ∧
      Ex P s.weight (fun x => (s.target x-t.eval x)^2) ≤ τ*mass s ∧
      (τ/A^2)*Ex P s.weight (fun x => (t.queries x : ℝ)) +
        frontier P (entropyCost P) s t ≤ entropyCost P s := by
  obtain ⟨t,ht,hr,he,hq,hb⟩ := light_stop_tree P hP0 hP1 R A τ hA hτ _ s le_rfl hs
  refine ⟨t,ht,hr,he,hq,?_,?_⟩
  · rw [← frontier_risk_exact P hP1 s t ht]
    exact exits_frontier_risk P hP1 τ s t he
  · rw [← expectedReads_eq P hP1 s t ht]
    exact hb

#print axioms Nightfall.CausalObservation.expectedReads_eq
#print axioms Nightfall.CausalObservation.exits_frontier_risk
#print axioms Nightfall.CausalObservation.light_stop_tree
#print axioms Nightfall.CausalObservation.light_stop_terminal
end Nightfall.CausalObservation
