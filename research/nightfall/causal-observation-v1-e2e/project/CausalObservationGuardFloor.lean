import CausalObservationDeadline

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

-- Exact integer private coefficient from manuscript (3).
theorem heavy_prepass_floor (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (D : ι → ℝ) (hD : Envelope s.target D) (hcap : ∑ i, D i ≤ A)
    (hzero : ∀ i, i ∉ R \ s.read → D i = 0) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧
      everyLeaf P (LightState R A τ) s t ∧
      (∀ x, (t.queries x : ℝ) ≤ A^2/(2*τ)) ∧
      expectedReads P s t ≤ (⌊A^2/(2*τ)⌋ : ℝ)*mass s := by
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
    have hi : (S.card : ℤ) ≤ ⌊A^2/(2*τ)⌋ := by
      apply Int.le_floor.mpr
      exact_mod_cast hcard
    have hf : (S.card : ℝ) ≤ (⌊A^2/(2*τ)⌋ : ℝ) := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right hf (Finset.sum_nonneg fun θ _ => hv θ)

theorem envelope_stage_floor (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : BoundedEnvelope R A s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      expectedReads P s t + (A^2/τ)*frontier P (entropyCost P) s t ≤
        (⌊A^2/(2*τ)⌋ : ℝ)*mass s + (A^2/τ)*entropyCost P s := by
  classical
  obtain ⟨hv,D,hD,hcap,hzero⟩ := hs
  obtain ⟨pre,hpre,hrel,hlight,_,hcost⟩ :=
    heavy_prepass_floor P hP0 hP1 R A τ hA hτ s hv D hD hcap hzero
  let C := LightState (Θ := Θ) (α := α) R A τ
  let Q (z : Posterior ι α Θ) (t : DTree ι α) : Prop :=
    legal P z t ∧ releasedTree P R z t ∧ exits P τ z t ∧
      (τ/A^2)*expectedReads P z t + frontier P (entropyCost P) z t ≤ entropyCost P z
  have hex (z : Posterior ι α Θ) (hz : C z) : ∃ t, Q z t := by
    obtain ⟨t,ht,hr,he,_,hb⟩ := light_stop_tree P hP0 hP1 R A τ hA hτ _ z le_rfl hz
    exact ⟨t,ht,hr,he,hb⟩
  let next (z : Posterior ι α Θ) : DTree ι α :=
    if h : C z then (hex z h).choose else .leaf (mmean P z.weight z.target) false
  have hn (z : Posterior ι α Θ) (hz : C z) : Q z (next z) := by
    simpa [next,hz] using (hex z hz).choose_spec
  let t := graft P next s pre
  obtain ⟨ht,hr⟩ := graft_legal P C R next s pre hpre hrel hlight
    (fun z hz => ⟨(hn z hz).1,(hn z hz).2.1⟩)
  have he := graft_exits P C τ next s pre hlight (fun z hz => (hn z hz).2.2.1)
  refine ⟨t,ht,hr,he,?_⟩
  have hgain := frontier_leaf_le P C
    (fun z => (τ/A^2)*expectedReads P z (next z) + frontier P (entropyCost P) z (next z))
    (entropyCost P) s pre hlight (fun z hz => (hn z hz).2.2.2)
  rw [frontier_add,frontier_smul] at hgain
  have hi := frontier_info_noninc P hP0 hP1 s pre hv hpre
  have hg := hgain.trans hi
  have hτA : 0 < τ/A^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ A^2/τ by positivity)
  have hcancel : (A^2/τ)*(τ/A^2) = 1 := by field_simp [hτ.ne',hA.ne']
  change expectedReads P s (graft P next s pre) +
    (A^2/τ)*frontier P (entropyCost P) s (graft P next s pre) ≤ _
  rw [graft_expectedReads,graft_frontier]
  rw [mul_add,← mul_assoc,hcancel,one_mul] at hmul
  linarith only [hmul,hcost]

theorem guarded_stage_floor (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (r : ℕ) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (hs : GuardProfile R r A s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      (∀ x, t.queries x ≤ (R \ s.read).card) ∧
      expectedReads P s t+(A^2/τ)*frontier P (entropyCost P) s t ≤
        ((r:ℝ)+(⌊A^2/(2*τ)⌋ : ℝ))*mass s+(A^2/τ)*entropyCost P s := by
  classical
  obtain ⟨S,hS,hr,hprof⟩ := hs
  obtain ⟨pre,hpre,hrel,hleaf,_,hcost⟩ := read_set_tree P hP0 hP1 R S s hS hv
  let C := BoundedEnvelope (Θ := Θ) (α := α) R A
  have hleaf' : everyLeaf P C s pre := by
    apply everyLeaf_mono P _ C _ s pre hleaf
    intro z hz
    obtain ⟨hw,hread,y,hy⟩ := hz
    obtain ⟨D,hD,hcap,hzero⟩ := hprof y
    refine ⟨hw,D,?_,hcap,?_⟩
    · rw [hy]; exact hD
    · rw [hread]; exact hzero
  let Q (z : Posterior ι α Θ) (t : DTree ι α) : Prop :=
    legal P z t ∧ releasedTree P R z t ∧ exits P τ z t ∧
      expectedReads P z t+(A^2/τ)*frontier P (entropyCost P) z t ≤
        ((⌊A^2/(2*τ)⌋ : ℝ))*mass z+(A^2/τ)*entropyCost P z
  have hex (z : Posterior ι α Θ) (hz : C z) : ∃ t, Q z t :=
    envelope_stage_floor P hP0 hP1 R A τ hA hτ z hz
  let next (z : Posterior ι α Θ) : DTree ι α :=
    if h : C z then (hex z h).choose else .leaf (mmean P z.weight z.target) false
  have hn (z : Posterior ι α Θ) (hz : C z) : Q z (next z) := by
    simpa [next,hz] using (hex z hz).choose_spec
  let t := graft P next s pre
  obtain ⟨ht,htR⟩ := graft_legal P C R next s pre hpre hrel hleaf'
    (fun z hz => ⟨(hn z hz).1,(hn z hz).2.1⟩)
  have he := graft_exits P C τ next s pre hleaf' (fun z hz => (hn z hz).2.2.1)
  refine ⟨t,ht,htR,he,released_depth P R s t htR,?_⟩
  have hc := frontier_leaf_le P C
    (fun z => expectedReads P z (next z)+(A^2/τ)*frontier P (entropyCost P) z (next z))
    (fun z => ((⌊A^2/(2*τ)⌋ : ℝ))*mass z+(A^2/τ)*entropyCost P z)
    s pre hleaf' (fun z hz => (hn z hz).2.2.2)
  simp only [frontier_add,frontier_smul,frontier_mass P hP1] at hc
  have hi := frontier_info_noninc P hP0 hP1 s pre hv hpre
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ A^2/τ by positivity)
  have hcr : (S.card : ℝ) ≤ r := by exact_mod_cast hr
  have hcost' := mul_le_mul_of_nonneg_right hcr
    (show 0 ≤ mass s from Finset.sum_nonneg fun θ _ => hv θ)
  change expectedReads P s (graft P next s pre)+(A^2/τ)*
    frontier P (entropyCost P) s (graft P next s pre) ≤ _
  rw [graft_expectedReads,graft_frontier,hcost]
  linarith only [hc,hi',hcost']


theorem guarded_floor_construction (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (k r : ℕ) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hp : ∀ H s, (∀ θ, 0 ≤ s.weight θ) →
      GuardProfile (R k) r A (retarget s (select k H))) :
    StageConstruction P R select k ⟨τ,(r:ℝ)+(⌊A^2/(2*τ)⌋ : ℝ),A^2/τ⟩ := by
  intro H s hv
  obtain ⟨t,ht,hr,he,_,hc⟩ := guarded_stage_floor P hP0 hP1 (R k) r A τ hA hτ
    (retarget s (select k H)) hv (hp H s hv)
  exact ⟨t,ht,hr,he,hc⟩

-- A=0 is not excluded in the manuscript's guarded profile.
theorem zero_guarded_stage (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (r : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (hs : GuardProfile R r 0 s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      expectedReads P s t ≤ (r:ℝ)*mass s := by
  classical
  obtain ⟨S,hS,hr,hprof⟩ := hs
  obtain ⟨t,ht,htR,hleaf,_,hE⟩ := read_set_tree P hP0 hP1 R S s hS hv
  have hmap : ∀ z : Posterior ι α Θ,
      ((∀ θ, 0 ≤ z.weight θ) ∧ z.read = s.read ∪ S ∧
        ∃ y, z.target = masked s.target S y) → risk P z ≤ τ*mass z := by
    intro z hz
    obtain ⟨hw,_,y,hy⟩ := hz
    obtain ⟨D,hD,hcap,_⟩ := hprof y
    rw [← hy] at hD
    rw [zero_envelope_exit P hP0 hP1 z hw D hD hcap]
    exact mul_nonneg hτ (Finset.sum_nonneg fun θ _ => hw θ)
  have he : exits P τ s t := by
    have hh := everyLeaf_mono P _ _ hmap s t hleaf
    clear hmap hleaf
    induction t generalizing s with
    | leaf c b => exact hh
    | node j next ih => exact fun b => ih b _ (hh b)
  refine ⟨t,ht,htR,he,?_⟩
  rw [hE]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
    (Finset.sum_nonneg fun θ _ => hv θ)

theorem zero_guarded_construction (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : ℕ → Finset ι) (select : ℕ → PaidHistory ι α → ((ι → α) → ℝ))
    (k r : ℕ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hp : ∀ H s, (∀ θ, 0 ≤ s.weight θ) →
      GuardProfile (R k) r 0 (retarget s (select k H))) :
    StageConstruction P R select k ⟨τ,(r:ℝ),0⟩ := by
  intro H s hv
  obtain ⟨t,ht,hr,he,hc⟩ := zero_guarded_stage P hP0 hP1 (R k) r τ hτ
    (retarget s (select k H)) hv (hp H s hv)
  refine ⟨t,ht,hr,he,?_⟩
  simpa using hc

end Nightfall.CausalObservation
