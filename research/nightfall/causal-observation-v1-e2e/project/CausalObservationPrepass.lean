import CausalObservationStopping

/-! A finite physical-coordinate prepass and continuation combinator.
All queried coordinates belong to a fixed subset of the released unread
coordinates. Continuations receive actual posterior sections, not labels.
-/
namespace Nightfall.CausalObservation
open Finset
open Nightfall.Route1Polylog
open Nightfall.PaperVI
open Nightfall.ProductSpace.Transfer
open Nightfall.ProductSpace.Influence
open Nightfall.ProductSpace.RowBound
open Nightfall.ProductSpace.Simulation
open Nightfall.ProductSpace.Mixture

variable {ι α Θ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype Θ] [DecidableEq Θ] [Nonempty Θ]

def masked (g : (ι → α) → ℝ) (S : Finset ι) (y : ι → α) : (ι → α) → ℝ :=
  fun x => g (fun i => if i ∈ S then y i else x i)

theorem masked_empty (g : (ι → α) → ℝ) (y : ι → α) : masked g ∅ y = g := by
  funext x
  simp [masked]

theorem masked_insert (g : (ι → α) → ℝ) (S : Finset ι) (j : ι)
    (hj : j ∉ S) (b : α) (y : ι → α) :
    masked (sect g j b) S y = masked g (insert j S) (Function.update y j b) := by
  funext x
  unfold masked sect
  congr 1
  funext i
  by_cases hi : i = j
  · subst i; simp
  · by_cases hs : i ∈ S <;> simp [hi,hs,Function.update_of_ne]

theorem masked_envelope (g : (ι → α) → ℝ) (D : ι → ℝ) (hD : Envelope g D)
    (S : Finset ι) (y : ι → α) :
    Envelope (masked g S y) (fun i => if i ∈ S then 0 else D i) := by
  classical
  refine ⟨fun i => by split_ifs <;> first | exact le_rfl | exact hD.1 i,?_⟩
  intro i x a
  by_cases hi : i ∈ S
  · have he : (fun k => if k ∈ S then y k else Function.update x i a k) =
        (fun k => if k ∈ S then y k else x k) := by
      funext k
      by_cases hk : k = i
      · subst k; simp [hi]
      · simp [Function.update_of_ne hk]
    simp [masked,hi,he]
  · have he : (fun k => if k ∈ S then y k else Function.update x i a k) =
        Function.update (fun k => if k ∈ S then y k else x k) i a := by
      funext k
      by_cases hk : k = i
      · subst k; simp [hi]
      · simp [Function.update_of_ne hk]
    simp only [masked,hi,if_false,he]
    exact hD.2 i _ a

def everyLeaf (P : Θ → ι → α → ℝ) (C : Posterior ι α Θ → Prop) :
    Posterior ι α Θ → DTree ι α → Prop
  | s, .leaf _ _ => C s
  | s, .node j next => ∀ b, everyLeaf P C (child P s j b) (next b)

noncomputable def graft (P : Θ → ι → α → ℝ)
    (next : Posterior ι α Θ → DTree ι α) :
    Posterior ι α Θ → DTree ι α → DTree ι α
  | s, .leaf _ _ => next s
  | s, .node j ts => .node j fun b => graft P next (child P s j b) (ts b)

theorem graft_legal (P : Θ → ι → α → ℝ) (C : Posterior ι α Θ → Prop)
    (R : Finset ι) (next : Posterior ι α Θ → DTree ι α)
    (s : Posterior ι α Θ) (t : DTree ι α)
    (ht : legal P s t) (hr : releasedTree P R s t)
    (hC : everyLeaf P C s t)
    (hn : ∀ z, C z → legal P z (next z) ∧ releasedTree P R z (next z)) :
    legal P s (graft P next s t) ∧ releasedTree P R s (graft P next s t) := by
  induction t generalizing s with
  | leaf c b => exact hn s hC
  | node j ts ih =>
      exact ⟨⟨ht.1,fun b => (ih b _ (ht.2 b) (hr.2.2 b) (hC b)).1⟩,
        ⟨hr.1,hr.2.1,fun b => (ih b _ (ht.2 b) (hr.2.2 b) (hC b)).2⟩⟩

theorem graft_exits (P : Θ → ι → α → ℝ) (C : Posterior ι α Θ → Prop)
    (τ : ℝ) (next : Posterior ι α Θ → DTree ι α)
    (s : Posterior ι α Θ) (t : DTree ι α) (hC : everyLeaf P C s t)
    (hn : ∀ z, C z → exits P τ z (next z)) :
    exits P τ s (graft P next s t) := by
  induction t generalizing s with
  | leaf c b => exact hn s hC
  | node j ts ih => exact fun b => ih b _ (hC b)

theorem graft_expectedReads (P : Θ → ι → α → ℝ)
    (next : Posterior ι α Θ → DTree ι α)
    (s : Posterior ι α Θ) (t : DTree ι α) :
    expectedReads P s (graft P next s t) =
      expectedReads P s t + frontier P (fun z => expectedReads P z (next z)) s t := by
  induction t generalizing s with
  | leaf c b => simp [graft,expectedReads,frontier]
  | node j ts ih =>
      simp only [graft,expectedReads,frontier,ih,Finset.sum_add_distrib]
      ring

theorem graft_frontier (P : Θ → ι → α → ℝ)
    (next : Posterior ι α Θ → DTree ι α) (F : Posterior ι α Θ → ℝ)
    (s : Posterior ι α Θ) (t : DTree ι α) :
    frontier P F s (graft P next s t) =
      frontier P (fun z => frontier P F z (next z)) s t := by
  induction t generalizing s with
  | leaf c b => rfl
  | node j ts ih => simp only [graft,frontier,ih]

theorem frontier_leaf_le (P : Θ → ι → α → ℝ) (C : Posterior ι α Θ → Prop)
    (F G : Posterior ι α Θ → ℝ)
    (s : Posterior ι α Θ) (t : DTree ι α)
    (hC : everyLeaf P C s t) (h : ∀ z, C z → F z ≤ G z) :
    frontier P F s t ≤ frontier P G s t := by
  induction t generalizing s with
  | leaf c b => exact h s hC
  | node j ts ih => exact Finset.sum_le_sum fun b _ => ih b _ (hC b)

/-- Actual information nonincrease on any legal coordinate tree. -/
theorem frontier_info_noninc (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (s : Posterior ι α Θ) (t : DTree ι α)
    (hv : ∀ θ, 0 ≤ s.weight θ) (ht : legal P s t) :
    frontier P (entropyCost P) s t ≤ entropyCost P s := by
  induction t generalizing s with
  | leaf c b => exact le_rfl
  | node j ts ih =>
      obtain ⟨hj,hnext⟩ := ht
      have hs : (∑ b, frontier P (entropyCost P) (child P s j b) (ts b)) ≤
          ∑ b, entropyCost P (child P s j b) :=
        Finset.sum_le_sum fun b _ => ih b _ (fun θ => mul_nonneg (hv θ) (hP0 θ j b)) (hnext b)
      have hc := info_chain_total P hP0 hP1 s.read j hj s.weight hv
      have hn := informationGain_nonneg P hP0 hP1 s.weight hv j
      change (∑ b, entropyCost P (child P s j b)) + informationGain P s.weight j = entropyCost P s at hc
      change (∑ b, frontier P (entropyCost P) (child P s j b) (ts b)) ≤ entropyCost P s
      linarith only [hs,hc,hn]

/-- Read the given set, exactly once per coordinate, with explicit
conditional sections at every terminal. The finite set is not an oracle
and its selection must be computed from the current paid transcript. -/
theorem read_set_tree (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (S : Finset ι) :
    ∀ (s : Posterior ι α Θ), S ⊆ R \ s.read →
      (∀ θ, 0 ≤ s.weight θ) →
      ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧
        everyLeaf P (fun z => (∀ θ, 0 ≤ z.weight θ) ∧ z.read = s.read ∪ S ∧
          ∃ y, z.target = masked s.target S y) s t ∧
        (∀ x, t.queries x = S.card) ∧
        expectedReads P s t = (S.card : ℝ)*mass s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro s hs hv
      refine ⟨.leaf (mmean P s.weight s.target) false,rfl,True.intro,?_,?_,?_⟩
      · exact ⟨hv,by simp,Classical.arbitrary _,(masked_empty _ _).symm⟩
      · intro x; simp [DTree.queries]
      · simp [expectedReads]
  | insert j S hj ih =>
      intro s hS hv
      have hjmem := hS (Finset.mem_insert_self j S)
      have hjR := (Finset.mem_sdiff.mp hjmem).1
      have hjB := (Finset.mem_sdiff.mp hjmem).2
      have hsub (b : α) : S ⊆ R \ (child P s j b).read := by
        intro i hi
        have hm := Finset.mem_sdiff.mp (hS (Finset.mem_insert_of_mem hi))
        exact Finset.mem_sdiff.mpr ⟨hm.1,fun he =>
          (Finset.mem_insert.mp he).elim (fun hij => hj (hij ▸ hi)) hm.2⟩
      choose ts ht using fun b =>
        ih (child P s j b) (hsub b) (fun θ => mul_nonneg (hv θ) (hP0 θ j b))
      refine ⟨.node j ts,⟨hjB,fun b => (ht b).1⟩,
        ⟨hjR,hjB,fun b => (ht b).2.1⟩,?_,?_,?_⟩
      · intro b
        have hl := (ht b).2.2.1
        have hmap : ∀ z : Posterior ι α Θ,
            ((∀ θ, 0 ≤ z.weight θ) ∧ z.read = (child P s j b).read ∪ S ∧
              ∃ y, z.target = masked (child P s j b).target S y) →
            ((∀ θ, 0 ≤ z.weight θ) ∧ z.read = s.read ∪ insert j S ∧
              ∃ y, z.target = masked s.target (insert j S) y) := by
          intro z hz
          obtain ⟨hw,hr,y,hy⟩ := hz
          refine ⟨hw,?_,Function.update y j b,?_⟩
          · rw [hr]
            ext i
            simp only [child,Finset.mem_union,Finset.mem_insert]
            tauto
          · rw [hy]
            exact masked_insert s.target S j hj b y
        generalize (child P s j b) = z at hl ⊢
        induction ts b generalizing z with
        | leaf c bad => exact hmap _ hl
        | node k next ih' => exact fun a => ih' a _ (hl a)
      · intro x
        simp [DTree.queries,(ht (x j)).2.2.2.1 x,Finset.card_insert_of_notMem hj]
        omega
      · change mass s + ∑ b, expectedReads P (child P s j b) (ts b) = _
        simp_rw [(ht _).2.2.2.2]
        rw [← Finset.mul_sum]
        have hm : (∑ b, mass (child P s j b)) = mass s := Vs_upd_sum P hP1 s.weight j
        rw [hm,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
        ring

/-- Heavy-coordinate elimination leaves a light actual posterior section. -/
theorem heavy_prepass (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (D : ι → ℝ) (hD : Envelope s.target D) (hcap : ∑ i, D i ≤ A)
    (hzero : ∀ i, i ∉ R \ s.read → D i = 0) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧
      everyLeaf P (LightState R A τ) s t ∧
      (∀ x, (t.queries x : ℝ) ≤ A^2/(2*τ)) ∧
      expectedReads P s t ≤ (A^2/(2*τ))*mass s := by
  classical
  let S := (R \ s.read).filter (fun i => 2*τ/A < D i)
  have hsub : S ⊆ R \ s.read := fun i hi => (Finset.mem_filter.mp hi).1
  have hbig : ∀ i ∈ S, 2*τ/A ≤ D i := fun i hi => (Finset.mem_filter.mp hi).2.le
  have hcard := large_coordinate_count D A τ hA hτ hD.1 hcap S hbig
  obtain ⟨t,ht,hr,hl,hq,hE⟩ := read_set_tree P hP0 hP1 R S s hsub hv
  have hmap : ∀ z : Posterior ι α Θ,
      ((∀ θ, 0 ≤ z.weight θ) ∧ z.read = s.read ∪ S ∧ ∃ y, z.target = masked s.target S y) →
      LightState R A τ z := by
    intro z hz
    obtain ⟨hw,hread,y,hy⟩ := hz
    let E : ι → ℝ := fun i => if i ∈ S then 0 else D i
    refine ⟨hw,E,?_,?_,?_,?_⟩
    · rw [hy]
      exact masked_envelope s.target D hD S y
    · exact (Finset.sum_le_sum fun i _ => by dsimp [E]; split_ifs <;>
        first | exact hD.1 i | exact le_rfl).trans hcap
    · intro i
      dsimp [E]
      split_ifs with hi
      · positivity
      · by_cases h : i ∈ R \ s.read
        · by_contra! hn
          exact hi (Finset.mem_filter.mpr ⟨h,hn⟩)
        · rw [hzero i h]; positivity
    · intro i hi
      dsimp [E]
      split_ifs with hS
      · rfl
      · apply hzero
        intro hm
        apply hi
        rw [hread]
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm).1,
          fun hh => (Finset.mem_union.mp hh).elim (Finset.mem_sdiff.mp hm).2 hS⟩
  refine ⟨t,ht,hr,?_,?_,?_⟩
  · induction t generalizing s with
    | leaf c bad => exact hmap _ hl
    | node j next ih => exact fun b => ih b _ (hl b)
  · intro x; rw [hq x]; exact hcard
  · rw [hE]
    exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun θ _ => hv θ)

#print axioms Nightfall.CausalObservation.masked_envelope
#print axioms Nightfall.CausalObservation.graft_expectedReads
#print axioms Nightfall.CausalObservation.frontier_info_noninc
#print axioms Nightfall.CausalObservation.read_set_tree
#print axioms Nightfall.CausalObservation.heavy_prepass
end Nightfall.CausalObservation
