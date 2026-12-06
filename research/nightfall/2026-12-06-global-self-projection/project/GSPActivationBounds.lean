import GSPActivation

namespace Nightfall.GSP.Activation

open scoped BigOperators

/-- Useful activated coordinates, excluding the last command, whose
effect on the center has not yet arrived by the stated horizon. -/
def useful {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ : ℕ) : Finset I :=
  ((Finset.range (τ-1)).filter (fun j => (m j).u = 1)).image
    (fun j => orbit σ j head)

theorem bit_zero_or_one (u : F) : u = 0 ∨ u = 1 := by
  have hv := ZMod.val_lt u
  have h : u.val = 0 ∨ u.val = 1 := by omega
  rcases h with h | h
  · left
    apply ZMod.val_injective 2
    simpa [ZMod.val_zero] using h
  · right
    apply ZMod.val_injective 2
    simpa [ZMod.val_one_eq_one_mod] using h

theorem useful_constraints {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (τ : ℕ) :
    (∀ j, j+1 < τ → (m j).u * deltaX s z (orbit σ j head) = 0) ↔
      ∀ i ∈ useful σ head m τ, s.x i = z.x i := by
  constructor
  · intro h i hi
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    obtain ⟨hj,hu⟩ := Finset.mem_filter.mp hj
    have ht : j+1 < τ := by have := Finset.mem_range.mp hj; omega
    have hh := h j ht
    rw [hu,one_mul] at hh
    rw [←hji]
    exact sub_eq_zero.mp hh
  · intro h j hj
    rcases bit_zero_or_one (m j).u with hz|ho
    · simp [hz]
    · have hi : orbit σ j head ∈ useful σ head m τ := by
        apply Finset.mem_image.mpr
        refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho⟩,rfl⟩
      simp [ho,deltaX,h _ hi]

/-- Theorem 8.3: complete exact support of the passive-interface
transcript, using a feasible reference input rather than a chosen offset. -/
theorem passive_support {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (s z : State I) (τ : ℕ) (hτ : 1 ≤ τ)
    (hg : ∀ t < τ, (m t).g = 0) :
    (∀ t ≤ τ, (traj σ head m s t).c = (traj σ head m z t).c) ↔
      s.c = z.c ∧ s.a+s.b = z.a+z.b ∧
      ∀ i ∈ useful σ head m τ, s.x i = z.x i := by
  rw [passive_transcript_fiber σ head m s z τ hτ hg, useful_constraints]
  constructor
  · rintro ⟨hc,hb,hx⟩
    exact ⟨hc,by linear_combination hb,hx⟩
  · rintro ⟨hc,hb,hx⟩
    exact ⟨hc,by linear_combination hb,hx⟩

/-- Parametrize the exact posterior fiber by one free branch bit and the
unread microscopic coordinates. The equivalence is independent of
probability: uniformity follows by transporting the uniform finite prior. -/
noncomputable def passiveFiberEquiv {I : Type} [DecidableEq I]
    (z : State I) (S : Finset I) :
    (F × ({i : I // i ∉ S} → F)) ≃
      {s : State I // s.c=z.c ∧ s.a+s.b=z.a+z.b ∧ ∀ i ∈ S,s.x i=z.x i} where
  toFun p := ⟨⟨z.c,p.1,z.a+z.b-p.1,
      fun i => if hi : i ∈ S then z.x i else p.2 ⟨i,hi⟩⟩,
      by
        refine ⟨rfl,by ring,?_⟩
        intro i hi
        simp [hi]⟩
  invFun s := (s.val.a,fun i => s.val.x i.val)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      simp [i.property]
  right_inv s := by
    apply Subtype.ext
    apply State.ext
    · exact s.property.1.symm
    · rfl
    · have h := s.property.2.1
      linear_combination -h
    · funext i
      by_cases hi : i ∈ S
      · simp [hi, s.property.2.2 i hi]
      · simp [hi]

/-- The budget controls the number of distinct coordinates, not the
number of repeated reads or the raw number of possible transcripts. -/
theorem useful_card_le_commands {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ : ℕ) :
    (useful σ head m τ).card ≤
      ((Finset.range τ).filter (fun j => (m j).u=1)).card := by
  unfold useful
  apply le_trans Finset.card_image_le
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hu⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),hu⟩

theorem useful_card_le_horizon {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ : ℕ) : (useful σ head m τ).card ≤ τ-1 := by
  unfold useful
  exact le_trans Finset.card_image_le (by
    simpa using Finset.card_filter_le (s := Finset.range (τ-1)) (p := fun j => (m j).u=1))

/-- The fixed schedule attains every useful-coordinate budget k when
the first k positions of the cyclic orbit are distinct. -/
theorem useful_card_schedule {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ k : ℕ) (hk : k ≤ τ-1)
    (hu : ∀ j < τ-1, ((m j).u = 1 ↔ j < k))
    (hi : ∀ i < k, ∀ j < k, orbit σ i head = orbit σ j head → i=j) :
    (useful σ head m τ).card = k := by
  have hs : (Finset.range (τ-1)).filter (fun j => (m j).u=1) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj,ha⟩
      exact (hu j hj).mp ha
    · intro hj
      have ht : j < τ-1 := by omega
      exact ⟨ht,(hu j ht).mpr hj⟩
  unfold useful
  rw [hs,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi' j hj' hij
  exact hi i (Finset.mem_range.mp hi') j (Finset.mem_range.mp hj') hij

/-- A full-state recovery word. First expose a+b and all microscopic
coordinates with g=0, then activate g. This uses L+2 transitions;
the last u in the passive block is unnecessary. -/
theorem full_schedule_injective {I : Type} [DecidableEq I]
    (σ : I ≃ I) (head : I) (m : ℕ → Action) (L : ℕ)
    (hg : ∀ t < L+1, (m t).g=0)
    (hu : ∀ t < L, (m t).u=1)
    (hcover : ∀ i : I, ∃ j < L, orbit σ j head=i)
    (hfinal : (m (L+1)).g=1)
    (s z : State I)
    (h : ∀ t ≤ L+2, (traj σ head m s t).c=(traj σ head m z t).c) : s=z := by
  have hp := (passive_support σ head m s z (L+1) (by omega) hg).mp
    (fun t ht => h t (by omega))
  have hx : ∀ i, s.x i=z.x i := by
    intro i
    obtain ⟨j,hj,hji⟩ := hcover i
    apply hp.2.2 i
    apply Finset.mem_image.mpr
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hu j hj⟩,hji⟩
  have hr := ((full_transcript_fiber σ head m s z (L+2)).mp h).2 (L+1) (by omega)
  unfold rowEval at hr
  rw [hfinal,sub_self,zero_mul,add_zero] at hr
  simp [deltaX,hx] at hr
  apply State.ext
  · exact hp.1
  · exact sub_eq_zero.mp hr
  · have ha := sub_eq_zero.mp hr
    have hb := hp.2.1
    rw [ha] at hb
    exact add_left_cancel hb
  · exact funext hx

/-- Actual matrix rows of D_h as functions on the two branch columns
and microscopic columns. Bool false is a and true is b. -/
def Drow {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (t : ℕ) : Sum Bool I → F
  | .inl false => 1
  | .inl true => 1-(m t).g
  | .inr i => ∑ j ∈ Finset.range t,
      (1+(1-(m t).g)*(1-(m j).u)) * (if orbit σ j head=i then 1 else 0)

def baseRow {I : Type} : Sum Bool I → F
  | .inl _ => 1
  | .inr _ => 0

def coordRow {I : Type} [DecidableEq I] (i : I) : Sum Bool I → F
  | .inl _ => 0
  | .inr j => if i=j then 1 else 0

theorem passive_Drow {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (t : ℕ) (hg : (m t).g=0) :
    Drow σ head m t = baseRow +
      ∑ j ∈ (Finset.range t).filter (fun j => (m j).u=1),
        coordRow (orbit σ j head) := by
  funext i
  rcases i with b|i
  · cases b <;> simp [Drow,baseRow,coordRow,hg,Finset.sum_apply]
  · simp only [Drow,hg,passive_coeff,Pi.add_apply,baseRow,zero_add,
      Finset.sum_apply,coordRow]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    rcases bit_zero_or_one (m j).u with hz|ho
    · simp [hz]
    · simp [ho]

/-- A finite spanning family for every row, including adaptive words
after their actual action sequence is fixed. Its size is at most
1 + number of u activations + number of g activations. -/
def chargedU (m : ℕ → Action) (τ : ℕ) : Finset ℕ :=
  (Finset.range τ).filter (fun t => (m t).u=1)

def chargedG (m : ℕ → Action) (τ : ℕ) : Finset ℕ :=
  (Finset.range τ).filter (fun t => (m t).g=1)

noncomputable def generators {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ : ℕ) : Finset (Sum Bool I → F) := by
  classical
  exact {baseRow} ∪ ((chargedU m τ).image (fun j => coordRow (orbit σ j head))) ∪
    ((chargedG m τ).image (Drow σ head m))

theorem Drow_mem_span_generators {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ t : ℕ) (ht : t < τ) :
    Drow σ head m t ∈ Submodule.span F (↑(generators σ head m τ) : Set (Sum Bool I → F)) := by
  classical
  let G := Submodule.span F (↑(generators σ head m τ) : Set (Sum Bool I → F))
  rcases bit_zero_or_one (m t).g with hg|hg
  · rw [passive_Drow σ head m t hg]
    apply G.add_mem
    · apply Submodule.subset_span
      simp [generators]
    · apply G.sum_mem
      intro j hj
      obtain ⟨hj,hu⟩ := Finset.mem_filter.mp hj
      apply Submodule.subset_span
      change coordRow (orbit σ j head) ∈ generators σ head m τ
      have hjτ : j < τ := lt_trans (Finset.mem_range.mp hj) ht
      have hu' : j ∈ chargedU m τ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjτ,hu⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hu',rfl⟩))
  · apply Submodule.subset_span
    change Drow σ head m t ∈ generators σ head m τ
    have hg' : t ∈ chargedG m τ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hg⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,hg',rfl⟩)

theorem generators_card_bound {I : Type} [DecidableEq I] (σ : I ≃ I) (head : I)
    (m : ℕ → Action) (τ : ℕ) :
    (generators σ head m τ).card ≤ 1+(chargedU m τ).card+(chargedG m τ).card := by
  classical
  unfold generators
  calc
    _ ≤ ({baseRow} ∪ (chargedU m τ).image (fun j => coordRow (orbit σ j head))).card +
        ((chargedG m τ).image (Drow σ head m)).card := Finset.card_union_le _ _
    _ ≤ (1+(chargedU m τ).card)+(chargedG m τ).card := by
      apply Nat.add_le_add
      · exact le_trans (Finset.card_union_le _ _) (by
          simpa using Nat.add_le_add_left
            (Finset.card_image_le (s := chargedU m τ) (f := fun j => coordRow (orbit σ j head))) 1)
      · exact Finset.card_image_le

end Nightfall.GSP.Activation
