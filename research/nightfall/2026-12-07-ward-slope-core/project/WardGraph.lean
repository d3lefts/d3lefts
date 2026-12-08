import Main

/-! Finite combinatorial and algebraic proof layers of Common Geometry v5 §7.
The face-slide theorem is over the actual successor maps. Global graph
classification, deletion/bridge termination, and analytic asymptotics remain
separate statements. -/
open scoped BigOperators
namespace Nightfall.WardSlopeCore

-- Telescoping of arbitrary boundary weight products, keeping the common
-- spectral difference factored. A triple contains the two weights and
-- the local insertion weight.
noncomputable def leftProduct : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 1
  | t::ts => t.1 * leftProduct ts

noncomputable def rightProduct : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 1
  | t::ts => t.2.1 * rightProduct ts

noncomputable def insertionSum : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | t::ts => t.2.2 * rightProduct ts + t.1 * insertionSum ts

theorem boundary_product_telescope (d : ℝ) (ts : List (ℝ × ℝ × ℝ))
    (h : ∀ t ∈ ts, t.1-t.2.1 = d*t.2.2) :
    leftProduct ts - rightProduct ts = d*insertionSum ts := by
  induction ts with
  | nil => simp [leftProduct, rightProduct, insertionSum]
  | cons t ts ih =>
    have ht := h t (by simp)
    have htail : ∀ u ∈ ts, u.1-u.2.1 = d*u.2.2 :=
      fun u hu => h u (by simp [hu])
    have hi := ih htail
    simp only [leftProduct, rightProduct, insertionSum]
    calc
      _ = (t.1-t.2.1)*rightProduct ts +
          t.1*(leftProduct ts-rightProduct ts) := by ring
      _ = _ := by rw [ht, hi]; ring

-- Grade-restricted finite algebraic Ward law, before proving the geometric
-- bijection between the insertion sites and the target ribbon graphs.
theorem graded_boundary_telescope {G : Type*} (s : Finset G)
    (d : ℝ) (ts : G → List (ℝ × ℝ × ℝ))
    (h : ∀ g ∈ s, ∀ t ∈ ts g, t.1-t.2.1 = d*t.2.2) :
    (∑ g ∈ s, leftProduct (ts g)) - (∑ g ∈ s, rightProduct (ts g)) =
      d*(∑ g ∈ s, insertionSum (ts g)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  exact boundary_product_telescope d (ts g) (h g hg)

section Slide
variable {D C : Type*} [DecidableEq D]

-- Old face arrows: a ↦ k ↦ φ k and b ↦ φ b.
-- Slide deletes k from its old cyclic word and reinserts it after b.
def slideFace (φ : D → D) (a b k x : D) : D :=
  if x=a then φ k else if x=b then φ a else if x=k then φ b else φ x

def moveFaceColor (c : D → C) (k t : D) (x : D) : C :=
  if x=k then c t else c x

theorem slide_color_forward (φ : D → D) (a b k : D) (c : D → C)
    (hφ : Function.Injective φ) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (ha : φ a = k) (hc : ∀ x, c (φ x)=c x) :
    ∀ x, moveFaceColor c k (φ b) (slideFace φ a b k x) =
      moveFaceColor c k (φ b) x := by
  have hnot : ∀ x, x ≠ a → φ x ≠ k := by
    intro x hx he
    apply hx
    exact hφ (he.trans ha.symm)
  have hk' : φ k ≠ k := hnot k (Ne.symm hak)
  have hb' : φ b ≠ k := hnot b (Ne.symm hab)
  intro x
  by_cases hxa : x=a
  · subst x
    simp only [slideFace, if_pos rfl, moveFaceColor, if_neg hk', if_neg hak]
    calc
      c (φ k) = c k := hc k
      _ = c a := by rw [← ha]; exact hc a
  · by_cases hxb : x=b
    · subst x
      simp [slideFace, moveFaceColor, hxa, hbk, ha, hc b]
    · by_cases hxk : x=k
      · subst x
        simp [slideFace, moveFaceColor, hxa, hxb, hb']
      · simp [slideFace, moveFaceColor, hxa, hxb, hxk, hnot x hxa, hc x]

theorem slide_color_backward (φ : D → D) (a b k : D) (c : D → C)
    (hφ : Function.Injective φ) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (ha : φ a = k) (hc : ∀ x, c (slideFace φ a b k x)=c x) :
    ∀ x, moveFaceColor c k (φ k) (φ x)=moveFaceColor c k (φ k) x := by
  have hnot : ∀ x, x ≠ a → φ x ≠ k := by
    intro x hx he
    apply hx
    exact hφ (he.trans ha.symm)
  have hk' : φ k ≠ k := hnot k (Ne.symm hak)
  have hb' : φ b ≠ k := hnot b (Ne.symm hab)
  have hca : c (φ k)=c a := by simpa [slideFace] using hc a
  have hcb : c k=c b := by simpa [slideFace, Ne.symm hab, ha] using hc b
  have hck : c (φ b)=c k := by simpa [slideFace, Ne.symm hak, Ne.symm hbk] using hc k
  intro x
  by_cases hxa : x=a
  · subst x
    simp [moveFaceColor,ha,hak,hca]
  · by_cases hxb : x=b
    · subst x
      simp [moveFaceColor,hb',hbk,hck,hcb]
    · by_cases hxk : x=k
      · subst x
        simp [moveFaceColor,hk']
      · have hh : c (φ x)=c x := by
          simpa [slideFace,hxa,hxb,hxk] using hc x
        simp [moveFaceColor,hnot x hxa,hxk,hh]

-- All invariant face-label assignments correspond bijectively.
-- With labels identifying each old face, this is the local face preservation
-- mechanism; it does not yet derive the global bridge-tree classification.
def slideColorEquiv (φ : D → D) (a b k : D)
    (hφ : Function.Injective φ) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (ha : φ a = k) :
    {c : D → C // ∀ x, c (φ x)=c x} ≃
      {c : D → C // ∀ x, c (slideFace φ a b k x)=c x} where
  toFun c := ⟨moveFaceColor c.1 k (φ b),
    slide_color_forward φ a b k c.1 hφ hab hak hbk ha c.2⟩
  invFun c := ⟨moveFaceColor c.1 k (φ k),
    slide_color_backward φ a b k c.1 hφ hab hak hbk ha c.2⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    have hk' : φ k ≠ k := by
      intro he
      exact hak (hφ (ha.trans he.symm))
    by_cases hx : x=k
    · subst x
      simp [moveFaceColor,hk',c.2 k]
    · simp [moveFaceColor,hx]
  right_inv c := by
    apply Subtype.ext
    funext x
    have hb' : φ b ≠ k := by
      intro he
      exact hab (hφ (ha.trans he.symm))
    have hck : c.1 (φ b)=c.1 k := by
      simpa [slideFace,Ne.symm hak,Ne.symm hbk] using c.2 k
    by_cases hx : x=k
    · subst x
      simp [moveFaceColor,hb',hck]
    · simp [moveFaceColor,hx]

theorem slide_color_bijection (φ : D → D) (a b k : D)
    (hφ : Function.Injective φ) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (ha : φ a = k) :
    Nonempty ({c : D → C // ∀ x, c (φ x)=c x} ≃
      {c : D → C // ∀ x, c (slideFace φ a b k x)=c x}) :=
  ⟨slideColorEquiv φ a b k hφ hab hak hbk ha⟩

-- The actual rotation modification of CG Theorem 7.9.
def slideRotation (ρ ι : D → D) (j e w x : D) : D :=
  if x=w then ρ j else if x=e then ι j else if x=j then ρ e else ρ x

theorem rotation_slide_face_formula (ρ ι : D → D) (j e w : D)
    (hi : Function.Involutive ι) (he : ρ j=e) (hw : ρ w=ι j) :
    slideRotation ρ ι j e w ∘ ι =
      slideFace (ρ ∘ ι) (ι w) (ι e) (ι j) := by
  funext x
  have hiff (z : D) : ι x=z ↔ x=ι z := by
    constructor
    · intro h
      simpa only [hi x] using congrArg ι h
    · intro h
      rw [h,hi z]
  simp only [Function.comp_apply,slideRotation,slideFace,hiff,hi,hw]

end Slide

-- Worked ribbon-map example from CG Theorem 7.9. Entries are exact darts.
def exPair : Fin 9 → Fin 9 := ![1,0,3,2,5,4,7,6,8]
def exOld : Fin 9 → Fin 9 := ![8,2,0,4,5,6,7,3,1]
def exNew : Fin 9 → Fin 9 := ![8,4,0,5,2,6,7,3,1]
def exOldFace : Fin 9 → Fin 9 := ![2,8,4,0,6,5,3,7,1]
def exNewFace : Fin 9 → Fin 9 := ![4,8,5,0,6,2,3,7,1]

theorem exact_slide_witness :
    (∀ x, exPair (exPair x)=x) ∧
    (∀ x, exOld (exPair x)=exOldFace x) ∧
    (∀ x, exNew (exPair x)=exNewFace x) ∧
    (∀ x, slideRotation exOld exPair 3 4 1 x=exNew x) := by
  decide

end Nightfall.WardSlopeCore
