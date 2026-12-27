import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/- The selection argument of Theorem 8. An exact dual on each fixed
   menu is supplied via soundness and attainment. The paper proves these
   hypotheses analytically. Nothing here assumes a unique optimizer. -/
namespace ReportSelection

variable {I F X : Type*}

structure Dual (I F : Type*) where
  risk : Finset I → ℝ
  bound : F → ℝ
  supp : F → Finset I
  sound : ∀ (U : Finset I) (f : F), supp f ⊆ U → risk U ≤ bound f
  attain : ∀ U, ∃ f, supp f ⊆ U ∧ bound f = risk U

theorem works_iff (d : Dual I F) (U : Finset I) (b : ℝ) :
    d.risk U ≤ b ↔ ∃ f, d.supp f ⊆ U ∧ d.bound f ≤ b := by
  constructor
  · intro h
    obtain ⟨f, sub, hf⟩ := d.attain U
    exact ⟨f, sub, hf.le.trans h⟩
  · rintro ⟨f,sub,hf⟩
    exact (d.sound U f sub).trans hf

theorem cost_iff (d : Dual I F) (c : Finset I → ℝ) (mc : Monotone c) (b k : ℝ) :
    (∃ U, d.risk U ≤ b ∧ c U ≤ k) ↔
    (∃ f, d.bound f ≤ b ∧ c (d.supp f) ≤ k) := by
  constructor
  · rintro ⟨U, hu, hk⟩
    obtain ⟨f,sub,hf⟩ := (works_iff d U b).mp hu
    exact ⟨f,hf,(mc sub).trans hk⟩
  · rintro ⟨f,hf,hk⟩
    exact ⟨d.supp f, (d.sound _ f (by exact fun _ h => h)).trans hf,hk⟩

theorem full_accuracy (d : Dual I F) (full : Finset I)
    (all : ∀ f, d.supp f ⊆ full) (k : ℕ) :
    (∃ U, U ⊆ full ∧ d.risk U = d.risk full ∧ U.card ≤ k) ↔
    (∃ f, d.bound f = d.risk full ∧ (d.supp f).card ≤ k) := by
  constructor
  · rintro ⟨U,_,eq,hk⟩
    obtain ⟨f,sub,hf⟩ := d.attain U
    exact ⟨f,hf.trans eq,(Finset.card_le_card sub).trans hk⟩
  · rintro ⟨f,hf,hk⟩
    refine ⟨d.supp f,all f,le_antisymm ?_ ?_,hk⟩
    · exact (d.sound _ f (by exact fun _ h => h)).trans hf.le
    · obtain ⟨g,_,hg⟩ := d.attain (d.supp f)
      exact (d.sound _ g (all g)).trans hg.le

/-- No common report is allowed for a pair with gap above the tolerance. -/
theorem pair_test (g : X → ℝ) (separates : I → X → X → Prop)
    (common : Finset I → X → X → Prop) (U : Finset I) (b : ℝ)
    (midpoint : ∀ x y, common U x y ↔ ∀ i ∈ U, ¬ separates i x y) :
    (∀ x y, common U x y → |g x - g y| ≤ 2*b) ↔
    (∀ x y, 2*b < |g x - g y| → ∃ i ∈ U, separates i x y) := by
  classical
  constructor
  · intro h x y gap
    by_contra no
    have commonXY := (midpoint x y).mpr (fun i hi s => no ⟨i,hi,s⟩)
    exact (not_lt_of_ge (h x y commonXY)) gap
  · intro h x y m
    by_contra no
    obtain ⟨i,hi,s⟩ := h x y (lt_of_not_ge no)
    exact (midpoint x y).mp m i hi s

/-- Any list of pairwise exclusive requirements forces one report each. -/
theorem disjoint_floor {J : Type*} (U : Finset I) (obstacles : Finset J)
    (hits : I → J → Prop)
    (cover : ∀ j ∈ obstacles, ∃ i ∈ U, hits i j)
    (excl : ∀ i ∈ U, ∀ j ∈ obstacles, ∀ k ∈ obstacles,
      hits i j → hits i k → j = k) : obstacles.card ≤ U.card := by
  classical
  let V := {j // j ∈ obstacles}
  have h : ∀ j : V, ∃ i : {i // i ∈ U}, hits i.val j.val := by
    intro j
    obtain ⟨i,hi,e⟩ := cover j.val j.property
    exact ⟨⟨i,hi⟩,e⟩
  let f := fun j : V => Classical.choose (h j)
  have inj : Function.Injective f := by
    intro a b equal
    have hb : hits (f b).val b.val := Classical.choose_spec (h b)
    rw [← equal] at hb
    exact Subtype.ext (excl _ (f a).property _ a.property _ b.property
      (Classical.choose_spec (h a)) hb)
  simpa [V] using Fintype.card_le_of_injective f inj

end ReportSelection
#print axioms ReportSelection.works_iff
#print axioms ReportSelection.cost_iff
#print axioms ReportSelection.full_accuracy
#print axioms ReportSelection.pair_test
#print axioms ReportSelection.disjoint_floor

