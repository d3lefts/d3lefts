import GSFactorStatements
import GSClassicalMain

/-! Direct sums of simplex codes: length, dimension, dual words and classical order. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {m r : ℕ}

theorem word_add_self {κ : Type*} (x : Word κ) : x + x = 0 := by
  funext i
  exact z2_add_self _

theorem unitWord_nonzero {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    unitWord i ≠ (0 : Word κ) := by
  intro h
  have h1 := congrFun h i
  rw [unitWord_self] at h1
  exact z2_one_ne h1

theorem card_sites (m r : ℕ) : Fintype.card (Fin m × SimplexSite r) = m * (2 ^ r - 1) := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [Fintype.card_of_subtype (Finset.univ.erase (0 : Word (Fin r))) (fun x => by simp),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem simplexMap_apply (y : Fin m → Word (Fin r)) (p : Fin m × SimplexSite r) :
    simplexMap m r y p = ∑ i, p.2.1 i * y p.1 i := rfl

theorem simplexMap_injective (m r : ℕ) : Function.Injective (simplexMap m r) := by
  intro y z h
  funext j i
  have h1 := congrFun h (j, ⟨unitWord i, unitWord_nonzero i⟩)
  rw [simplexMap_apply, simplexMap_apply] at h1
  simp only [sum_unitWord] at h1
  exact h1

theorem finrank_simplexSum (m r : ℕ) :
    Module.finrank (ZMod 2) (simplexSum m r) = m * r := by
  unfold simplexSum
  rw [LinearMap.finrank_range_of_inj (simplexMap_injective m r), Module.finrank_pi_fintype]
  simp

/-- The syndrome of `v` in block `j`. -/
noncomputable def synd (v : Word (Fin m × SimplexSite r)) (j : Fin m) : Word (Fin r) :=
  fun i => ∑ u : SimplexSite r, v (j, u) * u.1 i

theorem synd_add (v w : Word (Fin m × SimplexSite r)) (j : Fin m) :
    synd (v + w) j = synd v j + synd w j := by
  funext i
  simp only [synd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem mem_dual_simplex {v : Word (Fin m × SimplexSite r)} :
    v ∈ dualCode (simplexSum m r) ↔ ∀ j, synd v j = 0 := by
  have key : ∀ y : Fin m → Word (Fin r),
      ∑ p, v p * simplexMap m r y p = ∑ j, ∑ i, synd v j i * y j i := by
    intro y
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [simplexMap_apply, synd, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
  constructor
  · intro h j
    funext i
    have h1 : ∑ p, v p * simplexMap m r (fun j' => if j' = j then unitWord i else 0) p = 0 :=
      h _ ⟨_, rfl⟩
    rw [key, Finset.sum_eq_single j] at h1
    · simp only [ite_true] at h1
      rw [dot_comm, sum_unitWord] at h1
      exact h1
    · intro j' _ hj
      simp [hj]
    · intro hn
      exact absurd (Finset.mem_univ j) hn
  · rintro h c ⟨y, rfl⟩
    rw [key]
    simp [h]

/-- A syndrome computed on a set of sites that contains the support of the block. -/
theorem synd_on (v : Word (Fin m × SimplexSite r)) (j : Fin m) (S : Finset (SimplexSite r))
    (h : ∀ u, u ∉ S → v (j, u) = 0) : synd v j = fun i => ∑ u ∈ S, v (j, u) * u.1 i := by
  funext i
  refine (Finset.sum_subset (Finset.subset_univ S) fun u _ hu => ?_).symm
  rw [h u hu, zero_mul]

theorem synd_unit (j j' : Fin m) (u : SimplexSite r) :
    synd (unitWord (j, u)) j' = if j' = j then u.1 else 0 := by
  split_ifs with h
  · subst h
    rw [synd_on _ j' {u} fun w hw => unitWord_ne fun e => hw (by
      rw [Finset.mem_singleton]; exact congrArg Prod.snd e)]
    funext i
    rw [Finset.sum_singleton, unitWord_self, one_mul]
  · rw [synd_on _ j' ∅ fun w _ => unitWord_ne fun e => h (congrArg Prod.fst e)]
    funext i
    simp

theorem z2_ne {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases z2_cases a with h0 | h1
  · exact absurd h0 h
  · exact h1

/-- A block with zero syndrome and one site in its support has two more. -/
theorem second_site {v : Word (Fin m × SimplexSite r)} {j : Fin m} (hs : synd v j = 0)
    {a : SimplexSite r} (ha : v (j, a) ≠ 0) : ∃ b, b ≠ a ∧ v (j, b) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := synd_on v j {a} fun u hu => hall u fun e => hu (Finset.mem_singleton.mpr e)
  apply a.2
  funext i
  have h2 := congrFun (h1.symm.trans hs) i
  simp only [Finset.sum_singleton] at h2
  rw [z2_ne ha, one_mul] at h2
  exact h2

theorem third_site {v : Word (Fin m × SimplexSite r)} {j : Fin m} (hs : synd v j = 0)
    {a b : SimplexSite r} (hab : b ≠ a) (ha : v (j, a) ≠ 0) (hb : v (j, b) ≠ 0) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ v (j, c) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h1 := synd_on v j {a, b} fun u hu => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact hall u hu.1 hu.2
  apply hab
  refine Subtype.ext ?_
  funext i
  have h2 := congrFun (h1.symm.trans hs) i
  simp only [Finset.sum_pair hab.symm] at h2
  rw [z2_ne ha, z2_ne hb, one_mul, one_mul] at h2
  exact (z2_eq_of_add _ _ h2).symm

theorem three_le_wt {v : Word (Fin m × SimplexSite r)} (hv : v ∈ dualCode (simplexSum m r))
    (h0 : v ≠ 0) : 3 ≤ wt v := by
  obtain ⟨⟨j, a⟩, ha⟩ := Function.ne_iff.mp h0
  have hs := mem_dual_simplex.mp hv j
  obtain ⟨b, hab, hb⟩ := second_site hs ha
  obtain ⟨c, hca, hcb, hc⟩ := third_site hs hab ha hb
  have h1 : ({(j, a), (j, b), (j, c)} : Finset (Fin m × SimplexSite r)) ⊆ diffSites v 0 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [(mem_supp _ _).mpr ha, (mem_supp _ _).mpr hb, (mem_supp _ _).mpr hc]
  have h2 : ({(j, a), (j, b), (j, c)} : Finset (Fin m × SimplexSite r)).card = 3 := by
    refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact fun e => hab (congrArg Prod.snd e).symm
    · exact fun e => hca (congrArg Prod.snd e).symm
    · exact fun e => hcb (congrArg Prod.snd e).symm
  rw [← h2]
  exact Finset.card_le_card h1

/-- The third point of the line through `a` and `b`. -/
def lineSite (a b : SimplexSite r) (h : b ≠ a) : SimplexSite r :=
  ⟨a.1 + b.1, fun e => h (Subtype.ext (funext fun i =>
    (z2_eq_of_add _ _ (congrFun e i)).symm))⟩

/-- The dual word of weight three on a line. -/
def lineWord (j : Fin m) (a b : SimplexSite r) (h : b ≠ a) : Word (Fin m × SimplexSite r) :=
  unitWord (j, a) + unitWord (j, b) + unitWord (j, lineSite a b h)

theorem lineWord_dual (j : Fin m) (a b : SimplexSite r) (h : b ≠ a) :
    lineWord j a b h ∈ dualCode (simplexSum m r) := by
  refine mem_dual_simplex.mpr fun j' => ?_
  unfold lineWord
  rw [synd_add, synd_add, synd_unit, synd_unit, synd_unit]
  split_ifs
  · exact word_add_self _
  · simp

theorem lineWord_off (j : Fin m) (a b : SimplexSite r) (h : b ≠ a)
    {p : Fin m × SimplexSite r} (h1 : p ≠ (j, a)) (h2 : p ≠ (j, b))
    (h3 : p ≠ (j, lineSite a b h)) : lineWord j a b h p = 0 := by
  unfold lineWord
  rw [Pi.add_apply, Pi.add_apply, unitWord_ne h1, unitWord_ne h2, unitWord_ne h3]
  rfl

theorem line_ne_left (a b : SimplexSite r) (h : b ≠ a) : a ≠ lineSite a b h := by
  intro e
  apply b.2
  funext i
  have h1 : a.1 i = a.1 i + b.1 i := congrFun (congrArg Subtype.val e) i
  exact left_eq_add.mp h1

theorem line_ne_right (a b : SimplexSite r) (h : b ≠ a) : b ≠ lineSite a b h := by
  intro e
  apply a.2
  funext i
  have h1 : b.1 i = a.1 i + b.1 i := congrFun (congrArg Subtype.val e) i
  exact right_eq_add.mp h1

theorem lineWord_left (j : Fin m) (a b : SimplexSite r) (h : b ≠ a) :
    lineWord j a b h (j, a) = 1 := by
  unfold lineWord
  rw [Pi.add_apply, Pi.add_apply, unitWord_self,
    unitWord_ne fun e => h (congrArg Prod.snd e).symm,
    unitWord_ne fun e => line_ne_left a b h (congrArg Prod.snd e), add_zero, add_zero]

theorem lineWord_right (j : Fin m) (a b : SimplexSite r) (h : b ≠ a) :
    lineWord j a b h (j, b) = 1 := by
  unfold lineWord
  rw [Pi.add_apply, Pi.add_apply, unitWord_self,
    unitWord_ne fun e => h (congrArg Prod.snd e),
    unitWord_ne fun e => line_ne_right a b h (congrArg Prod.snd e), zero_add, add_zero]

theorem lineWord_wt (j : Fin m) (a b : SimplexSite r) (h : b ≠ a) :
    wt (lineWord j a b h) ≤ 3 := by
  refine (wt_le_card {(j, a), (j, b), (j, lineSite a b h)} fun p hp => ?_).trans
    Finset.card_le_three
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  exact lineWord_off j a b h hp.1 hp.2.1 hp.2.2

/-- Adding a line word to a dual word through two of its sites lowers the weight. -/
theorem wt_add_line {v : Word (Fin m × SimplexSite r)} {j : Fin m} {a b : SimplexSite r}
    (h : b ≠ a) (ha : v (j, a) ≠ 0) (hb : v (j, b) ≠ 0) :
    wt (v + lineWord j a b h) < wt v := by
  let S := insert (j, lineSite a b h) (((diffSites v 0).erase (j, a)).erase (j, b))
  have h1 : wt (v + lineWord j a b h) ≤ S.card := by
    refine wt_le_card S fun p hp => ?_
    simp only [S, Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hp
    obtain ⟨hp3, hp⟩ := hp
    rw [Pi.add_apply]
    by_cases e1 : p = (j, a)
    · rw [e1, lineWord_left, z2_ne ha, z2_add_self]
    by_cases e2 : p = (j, b)
    · rw [e2, lineWord_right, z2_ne hb, z2_add_self]
    have h2 : v p = 0 := by
      by_contra hne
      exact hp e2 e1 ((mem_supp _ _).mpr hne)
    rw [h2, lineWord_off j a b h e1 e2 hp3, add_zero]
  have hma : (j, a) ∈ diffSites v 0 := (mem_supp _ _).mpr ha
  have hmb : (j, b) ∈ (diffSites v 0).erase (j, a) :=
    Finset.mem_erase.mpr ⟨fun e => h (congrArg Prod.snd e), (mem_supp _ _).mpr hb⟩
  have h3 : S.card ≤ (((diffSites v 0).erase (j, a)).erase (j, b)).card + 1 :=
    Finset.card_insert_le _ _
  have h4 := Finset.card_erase_add_one hmb
  have h5 := Finset.card_erase_add_one hma
  have h6 : wt v = (diffSites v 0).card := rfl
  omega

theorem dualOrder_simplex_le (m r : ℕ) : dualOrder (simplexSum m r) ≤ 3 := by
  refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) ?_)
  have key : ∀ n : ℕ, ∀ v ∈ dualCode (simplexSum m r), wt v ≤ n →
      v ∈ Submodule.span (ZMod 2) {v | v ∈ dualCode (simplexSum m r) ∧ wt v ≤ 3} := by
    intro n
    induction n with
    | zero =>
      intro v _ hw
      have h0 : v = 0 := by
        by_contra hne
        have := wt_pos hne
        omega
      rw [h0]
      exact Submodule.zero_mem _
    | succ n ih =>
      intro v hv hw
      by_cases h0 : v = 0
      · rw [h0]
        exact Submodule.zero_mem _
      obtain ⟨⟨j, a⟩, ha⟩ := Function.ne_iff.mp h0
      obtain ⟨b, hab, hb⟩ := second_site (mem_dual_simplex.mp hv j) ha
      have hl := lineWord_dual j a b hab
      have h1 := ih _ ((dualCode (simplexSum m r)).add_mem hv hl)
        (by have := wt_add_line hab ha hb; omega)
      have h2 := Submodule.add_mem _ h1 (Submodule.subset_span ⟨hl, lineWord_wt j a b hab⟩)
      rw [add_assoc, word_add_self, add_zero] at h2
      exact h2
  exact fun v hv => key _ v hv le_rfl

theorem three_le_dualOrder (hm : 1 ≤ m) (hr : 2 ≤ r) : 3 ≤ dualOrder (simplexSum m r) := by
  by_contra hlt
  let j : Fin m := ⟨0, by omega⟩
  let a : SimplexSite r := ⟨unitWord ⟨0, by omega⟩, unitWord_nonzero _⟩
  let b : SimplexSite r := ⟨unitWord ⟨1, by omega⟩, unitWord_nonzero _⟩
  have hab : b ≠ a := by
    intro e
    have h1 := congrFun (congrArg Subtype.val e) ⟨1, by omega⟩
    have h2 : (unitWord (⟨1, by omega⟩ : Fin r) : Word (Fin r)) ⟨1, by omega⟩ =
      (unitWord (⟨0, by omega⟩ : Fin r) : Word (Fin r)) ⟨1, by omega⟩ := h1
    rw [unitWord_self, unitWord_ne (by simp)] at h2
    exact z2_one_ne h2
  have hl := lineWord_dual j a b hab
  have hspec := dualOrder_spec (simplexSum m r)
  have hbot : Submodule.span (ZMod 2) {v | v ∈ dualCode (simplexSum m r) ∧
      wt v ≤ dualOrder (simplexSum m r)} ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨hv, hw⟩
    by_contra hne
    have := three_le_wt hv hne
    omega
  rw [hspec] at hbot
  have h0 : lineWord j a b hab = 0 := (Submodule.mem_bot _).mp (hbot hl)
  have h1 := congrFun h0 (j, a)
  rw [lineWord_left] at h1
  exact z2_one_ne h1

theorem covRadius_simplex_le (m r : ℕ) : covRadius (dualCode (simplexSum m r)) ≤ m := by
  classical
  refine Nat.sInf_le fun x => ?_
  let z : Word (Fin m × SimplexSite r) := fun p => if p.2.1 = synd x p.1 then 1 else 0
  have hz : ∀ j, synd z j = synd x j := by
    intro j
    by_cases h0 : synd x j = 0
    · rw [h0, synd_on z j ∅ fun u _ => if_neg fun e => u.2 (e.trans h0)]
      funext i
      simp
    · rw [synd_on z j {⟨synd x j, h0⟩} fun u hu => if_neg fun e =>
        hu (Finset.mem_singleton.mpr (Subtype.ext e))]
      funext i
      rw [Finset.sum_singleton]
      have h1 : z (j, ⟨synd x j, h0⟩) = 1 := if_pos rfl
      rw [h1, one_mul]
  refine ⟨x + z, mem_dual_simplex.mpr fun j => ?_, ?_⟩
  · rw [synd_add, hz, word_add_self]
  · rw [← add_assoc, word_add_self, zero_add]
    have h1 : (diffSites z 0).card ≤ (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr
        (Finset.mem_univ _)) ?_
      rintro ⟨j, u⟩ hu ⟨j', u'⟩ hu' (e : j = j')
      subst e
      have h2 : ∀ w : SimplexSite r, (j, w) ∈ (diffSites z 0 : Finset _) →
          w.1 = synd x j := by
        intro w hw
        by_contra hne
        exact (mem_supp _ _).mp hw (if_neg hne)
      have h3 : u = u' := Subtype.ext ((h2 u (Finset.mem_coe.mp hu)).trans
        (h2 u' (Finset.mem_coe.mp hu')).symm)
      rw [h3]
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1

theorem le_covRadius_simplex (m : ℕ) (hr : 1 ≤ r) :
    m ≤ covRadius (dualCode (simplexSum m r)) := by
  classical
  let a : SimplexSite r := ⟨unitWord ⟨0, by omega⟩, unitWord_nonzero _⟩
  let x : Word (Fin m × SimplexSite r) := fun p => if p.2 = a then 1 else 0
  have hx : ∀ j, synd x j = a.1 := by
    intro j
    rw [synd_on x j {a} fun u hu => if_neg fun e => hu (Finset.mem_singleton.mpr e)]
    funext i
    rw [Finset.sum_singleton]
    have h1 : x (j, a) = 1 := if_pos rfl
    rw [h1, one_mul]
  obtain ⟨v, hv, hw⟩ := covRadius_spec (dualCode (simplexSum m r)) x
  refine le_trans ?_ hw
  have h1 : (Finset.univ : Finset (Fin m)) ⊆ (diffSites (x + v) 0).image Prod.fst := by
    intro j _
    by_contra hnot
    have h2 : ∀ u, (x + v) (j, u) = 0 := by
      intro u
      by_contra hne
      exact hnot (Finset.mem_image.mpr ⟨(j, u), (mem_supp _ _).mpr hne, rfl⟩)
    have h3 : synd (x + v) j = 0 := by
      rw [synd_on _ j ∅ fun u _ => h2 u]
      funext i
      simp
    rw [synd_add, hx, mem_dual_simplex.mp hv j, add_zero] at h3
    exact a.2 h3
  have h4 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h4
  exact h4

theorem probOrder_simplexSum (hm : 1 ≤ m) (hr : 2 ≤ r) :
    probOrder (simplexSum m r) = max 3 m := by
  rw [probOrder_eq, le_antisymm (dualOrder_simplex_le m r) (three_le_dualOrder hm hr),
    le_antisymm (covRadius_simplex_le m r) (le_covRadius_simplex m (by omega))]

theorem simplexSum_ne_bot (hm : 1 ≤ m) (hr : 1 ≤ r) : simplexSum m r ≠ ⊥ := by
  intro h
  have h1 := finrank_simplexSum m r
  rw [h, finrank_bot] at h1
  have := Nat.mul_pos hm hr
  omega

end Nightfall.GeometryOfStatistics
