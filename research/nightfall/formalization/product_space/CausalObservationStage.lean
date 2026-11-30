import CausalObservationPrepass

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

theorem everyLeaf_mono (P : Θ → ι → α → ℝ) (C E : Posterior ι α Θ → Prop)
    (h : ∀ s, C s → E s) (s : Posterior ι α Θ) (t : DTree ι α)
    (ht : everyLeaf P C s t) : everyLeaf P E s t := by
  induction t generalizing s with
  | leaf c b => exact h s ht
  | node j ts ih => exact fun b => ih b _ (ht b)

theorem graft_depth (P : Θ → ι → α → ℝ) (C : Posterior ι α Θ → Prop)
    (next : Posterior ι α Θ → DTree ι α)
    (s : Posterior ι α Θ) (t : DTree ι α) (hC : everyLeaf P C s t)
    (k : ℕ) (hn : ∀ z, C z → ∀ x, (next z).queries x ≤ k) :
    ∀ x, (graft P next s t).queries x ≤ t.queries x+k := by
  induction t generalizing s with
  | leaf c b => intro x; simpa [graft,DTree.queries] using hn s hC x
  | node j ts ih =>
      intro x
      have h := ih (x j) _ (hC (x j)) x
      simp only [graft,DTree.queries]
      omega

theorem released_depth (P : Θ → ι → α → ℝ) (R : Finset ι)
    (s : Posterior ι α Θ) (t : DTree ι α) (h : releasedTree P R s t) :
    ∀ x, t.queries x ≤ (R \ s.read).card := by
  induction t generalizing s with
  | leaf c b => intro x; simp [DTree.queries]
  | node j ts ih =>
      intro x
      obtain ⟨hjR,hjB,hnext⟩ := h
      have hh := ih (x j) _ (hnext (x j)) x
      change (ts (x j)).queries x ≤ (R \ insert j s.read).card at hh
      rw [Finset.sdiff_insert,Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hjR,hjB⟩)] at hh
      have hpos := Finset.card_pos.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hjR,hjB⟩⟩
      simp only [DTree.queries]
      omega

/-- A target admits an actual full-product envelope on its released unread
coordinates. Guard readings will establish this predicate on their leaves. -/
def BoundedEnvelope (R : Finset ι) (A : ℝ) (s : Posterior ι α Θ) : Prop :=
  (∀ θ, 0 ≤ s.weight θ) ∧ ∃ D : ι → ℝ, Envelope s.target D ∧
    (∑ i, D i) ≤ A ∧ ∀ i, i ∉ R \ s.read → D i = 0

/-- Guarded stage after any paid guards, including heavy-coordinate
prepass. Both prepass and information phase are physical trees. -/
theorem envelope_stage (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hs : BoundedEnvelope R A s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      expectedReads P s t + (A^2/τ)*frontier P (entropyCost P) s t ≤
        (A^2/(2*τ))*mass s + (A^2/τ)*entropyCost P s := by
  classical
  obtain ⟨hv,D,hD,hcap,hzero⟩ := hs
  obtain ⟨pre,hpre,hrel,hlight,_,hcost⟩ :=
    heavy_prepass P hP0 hP1 R A τ hA hτ s hv D hD hcap hzero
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

/-- Source-level guarded profile on the current section, with a specified
paid guard set. Every possible assignment must admit the envelope. -/
def GuardProfile (R : Finset ι) (r : ℕ) (A : ℝ) (s : Posterior ι α Θ) : Prop :=
  ∃ S : Finset ι, S ⊆ R \ s.read ∧ S.card ≤ r ∧
    ∀ y : ι → α, ∃ D : ι → ℝ, Envelope (masked s.target S y) D ∧
      (∑ i, D i) ≤ A ∧ ∀ i, i ∉ R \ (s.read ∪ S) → D i = 0

/-- Full guarded stage, with actual guards and source-level cost charged
once to the residual entropy. Real rather than floor private coefficient
is used here; the exact integer floor is a separate rounding lemma. -/
theorem guarded_stage (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (R : Finset ι) (r : ℕ) (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (hs : GuardProfile R r A s) :
    ∃ t : DTree ι α, legal P s t ∧ releasedTree P R s t ∧ exits P τ s t ∧
      (∀ x, t.queries x ≤ (R \ s.read).card) ∧
      expectedReads P s t+(A^2/τ)*frontier P (entropyCost P) s t ≤
        ((r:ℝ)+A^2/(2*τ))*mass s+(A^2/τ)*entropyCost P s := by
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
        (A^2/(2*τ))*mass z+(A^2/τ)*entropyCost P z
  have hex (z : Posterior ι α Θ) (hz : C z) : ∃ t, Q z t :=
    envelope_stage P hP0 hP1 R A τ hA hτ z hz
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
    (fun z => (A^2/(2*τ))*mass z+(A^2/τ)*entropyCost P z)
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

/-- Zero-envelope endpoint: no information query is necessary. -/
theorem zero_envelope_exit (P : Θ → ι → α → ℝ)
    (hP0 : ∀ θ i a, 0 ≤ P θ i a) (hP1 : ∀ θ i, ∑ a, P θ i a = 1)
    (s : Posterior ι α Θ) (hv : ∀ θ, 0 ≤ s.weight θ)
    (D : ι → ℝ) (hD : Envelope s.target D) (hcap : ∑ i, D i ≤ 0) :
    risk P s = 0 := by
  have hz : ∑ i, D i = 0 := le_antisymm hcap (Finset.sum_nonneg fun i _ => hD.1 i)
  have hd : ∀ i, D i = 0 :=
    fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hD.1 i)).mp hz i (mem_univ i)
  have h := posterior_envelope_risk P hP0 hP1 s.weight hv s.target D hD
  simp [hd] at h
  exact le_antisymm h (mvar_nonneg_source P hP0 s.weight hv s.target)

#print axioms Nightfall.CausalObservation.graft_depth
#print axioms Nightfall.CausalObservation.released_depth
#print axioms Nightfall.CausalObservation.envelope_stage
#print axioms Nightfall.CausalObservation.guarded_stage
#print axioms Nightfall.CausalObservation.zero_envelope_exit
end Nightfall.CausalObservation
