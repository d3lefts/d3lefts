import GSReached

/-! The `[3,2,2]` pattern in explicit form. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_activeSites (C : Code ι) (i : ι) : i ∈ activeSites C ↔ ∃ c ∈ C, c i ≠ 0 := by
  classical
  unfold activeSites
  simp

/-- The data of an explicit pattern. -/
structure Pattern (C : Code ι) (a b e : ι) : Prop where
  ab : a ≠ b
  ae : a ≠ e
  be : b ≠ e
  mem : ∀ x : Word ι, x ∈ C ↔
    (x a + x b + x e = 0 ∧ ∀ i, i ≠ a → i ≠ b → i ≠ e → x i = 0)

namespace Pattern
variable {C : Code ι} {a b e : ι}

theorem swap_ab (h : Pattern C a b e) : Pattern C b a e := by
  refine ⟨h.ab.symm, h.be, h.ae, fun x => ?_⟩
  rw [h.mem x, add_comm (x a) (x b)]
  exact ⟨fun hx => ⟨hx.1, fun i h1 h2 => hx.2 i h2 h1⟩,
    fun hx => ⟨hx.1, fun i h1 h2 => hx.2 i h2 h1⟩⟩

theorem swap_be (h : Pattern C a b e) : Pattern C a e b := by
  refine ⟨h.ae, h.ab, h.be.symm, fun x => ?_⟩
  rw [h.mem x, add_right_comm (x a) (x b) (x e)]
  exact ⟨fun hx => ⟨hx.1, fun i h1 h2 h3 => hx.2 i h1 h3 h2⟩,
    fun hx => ⟨hx.1, fun i h1 h2 h3 => hx.2 i h1 h3 h2⟩⟩

theorem pair_mem (h : Pattern C a b e) : unitWord a + unitWord b ∈ C := by
  refine (h.mem _).mpr ⟨?_, fun i h1 h2 _ => ?_⟩
  · simp only [Pi.add_apply]
    rw [unitWord_self, unitWord_self, unitWord_ne h.ab, unitWord_ne h.ab.symm,
      unitWord_ne h.ae.symm, unitWord_ne h.be.symm, add_zero, zero_add, add_zero, add_zero,
      z2_add_self]
  · rw [Pi.add_apply, unitWord_ne h1, unitWord_ne h2, add_zero]

theorem third (h : Pattern C a b e) {x : Word ι} (hx : x ∈ C) : x e = x a + x b :=
  z2_third _ _ _ ((h.mem x).mp hx).1

theorem ext (h : Pattern C a b e) {x y : Word ι} (hx : x ∈ C) (hy : y ∈ C)
    (h1 : x a = y a) (h2 : x b = y b) : x = y := by
  funext i
  by_cases ha : i = a
  · rw [ha, h1]
  by_cases hb : i = b
  · rw [hb, h2]
  by_cases he : i = e
  · rw [he, h.third hx, h.third hy, h1, h2]
  · rw [((h.mem x).mp hx).2 i ha hb he, ((h.mem y).mp hy).2 i ha hb he]

theorem finrank (h : Pattern C a b e) : Module.finrank (ZMod 2) C = 2 := by
  let f : C →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x => ![(x : Word ι) a, (x : Word ι) b]
      map_add' := fun x y => by
        funext i
        fin_cases i <;> rfl
      map_smul' := fun t x => by
        funext i
        fin_cases i <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Subtype.ext (h.ext x.2 y.2 ?_ ?_)
      · exact congrFun hxy 0
      · exact congrFun hxy 1
    · intro p
      have e1 := h.swap_be.pair_mem
      have e2 := h.swap_ab.swap_be.pair_mem
      refine ⟨⟨p 0 • (unitWord a + unitWord e) + p 1 • (unitWord b + unitWord e),
        C.add_mem (C.smul_mem _ e1) (C.smul_mem _ e2)⟩, ?_⟩
      funext i
      fin_cases i
      · show p 0 * (unitWord a a + unitWord e a) + p 1 * (unitWord b a + unitWord e a) = p 0
        rw [unitWord_self, unitWord_ne h.ae, unitWord_ne h.ab]
        simp
      · show p 0 * (unitWord a b + unitWord e b) + p 1 * (unitWord b b + unitWord e b) = p 1
        rw [unitWord_self, unitWord_ne h.be, unitWord_ne h.ab.symm]
        simp
  rw [(LinearEquiv.ofBijective f hf).finrank_eq]
  simp

theorem active (h : Pattern C a b e) : activeSites C = {a, b, e} := by
  ext i
  rw [mem_activeSites]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, hi⟩
    by_contra hn
    simp only [not_or] at hn
    exact hi (((h.mem c).mp hc).2 i hn.1 hn.2.1 hn.2.2)
  · have key : ∀ {a b e : ι}, Pattern C a b e → ∃ c ∈ C, c a ≠ 0 := by
      intro a b e h
      refine ⟨_, h.pair_mem, ?_⟩
      rw [Pi.add_apply, unitWord_self, unitWord_ne h.ab, add_zero]
      exact z2_one_ne
    rintro (rfl | rfl | rfl)
    · exact key h
    · exact key h.swap_ab
    · exact key h.swap_be.swap_ab

theorem carries (h : Pattern C a b e) : Carries322 C :=
  ⟨h.finrank, by
    rw [h.active]
    exact Finset.card_eq_three.mpr ⟨a, b, e, h.ab, h.ae, h.be, rfl⟩⟩

theorem ne_bot (h : Pattern C a b e) : C ≠ ⊥ := by
  intro h0
  have h1 := h.finrank
  rw [h0, finrank_bot] at h1
  omega

theorem spanWeight_eq (h : Pattern C a b e) : spanWeight C = 2 := by
  have hw : ∀ i j : ι, wt (unitWord i + unitWord j) ≤ 2 := by
    intro i j
    refine (wt_le_card {i, j} fun k hk => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Pi.add_apply, unitWord_ne hk.1, unitWord_ne hk.2, add_zero]
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_)
    intro c hc
    have e1 := h.swap_be.pair_mem
    have e2 := h.swap_ab.swap_be.pair_mem
    have hexp : c = c a • (unitWord a + unitWord e) + c b • (unitWord b + unitWord e) := by
      refine h.ext hc (C.add_mem (C.smul_mem _ e1) (C.smul_mem _ e2)) ?_ ?_
      · show c a = c a * (unitWord a a + unitWord e a) + c b * (unitWord b a + unitWord e a)
        rw [unitWord_self, unitWord_ne h.ae, unitWord_ne h.ab]
        simp
      · show c b = c a * (unitWord a b + unitWord e b) + c b * (unitWord b b + unitWord e b)
        rw [unitWord_self, unitWord_ne h.be, unitWord_ne h.ab.symm]
        simp
    rw [hexp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e1, hw a e⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e2, hw b e⟩))
  · by_contra hlt
    rw [not_le] at hlt
    apply h.ne_bot
    rw [eq_bot_iff, ← low_spanWeight C]
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨hxC, hxw⟩ := hx
    have two : ∀ i j, i ≠ j → x i ≠ 0 → x j = 0 := by
      intro i j hij hi
      by_contra hj
      have h1 := two_le_wt hij hi hj
      omega
    show x = 0
    have hs := h.third hxC
    have ha : x a = 0 := by
      by_contra ha
      rw [two a b h.ab ha, two a e h.ae ha, add_zero] at hs
      exact ha hs.symm
    have hb : x b = 0 := by
      by_contra hb
      rw [ha, two b e h.be hb, zero_add] at hs
      exact hb hs.symm
    exact h.ext hxC C.zero_mem ha hb

theorem dual_eq (h : Pattern C a b e) {v : Word ι} (hv : v ∈ dualCode C) : v a = v b := by
  have h1 := hv _ h.pair_mem
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1
  have key : ∀ j, ∑ i, v i * unitWord j i = v j := by
    intro j
    rw [← sum_unitWord j v]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [key a, key b] at h1
  exact z2_eq_of_add _ _ h1

theorem dualOrder_eq (h : Pattern C a b e) : dualOrder C = 3 := by
  have hall : unitWord a + unitWord b + unitWord e ∈ dualCode C := by
    intro c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [sum_unitWord, sum_unitWord, sum_unitWord]
    exact ((h.mem c).mp hc).1
  have hidle : ∀ i, i ≠ a → i ≠ b → i ≠ e → unitWord i ∈ dualCode C := by
    intro i h1 h2 h3 c hc
    rw [sum_unitWord]
    exact ((h.mem c).mp hc).2 i h1 h2 h3
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_)
    intro v hv
    have hab := h.dual_eq hv
    have hae := h.swap_be.dual_eq hv
    have hexp : v = v a • (unitWord a + unitWord b + unitWord e) +
        ∑ i ∈ Finset.univ.filter (fun i => i ≠ a ∧ i ≠ b ∧ i ≠ e), v i • unitWord i := by
      funext m
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      by_cases hm : m ≠ a ∧ m ≠ b ∧ m ≠ e
      · rw [Finset.sum_eq_single_of_mem m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
          (fun k _ hk => by rw [unitWord_ne (Ne.symm hk), mul_zero]), unitWord_self,
          unitWord_ne hm.1, unitWord_ne hm.2.1, unitWord_ne hm.2.2]
        simp
      · rw [Finset.sum_eq_zero (fun k hk => by
          rw [unitWord_ne (i := m) (j := k) (fun hmk => hm (hmk ▸ (Finset.mem_filter.mp hk).2)),
            mul_zero]),
          add_zero]
        by_cases ha : m = a
        · rw [ha, unitWord_self, unitWord_ne h.ab, unitWord_ne h.ae]
          simp
        by_cases hb : m = b
        · rw [hb, unitWord_self, unitWord_ne h.ab.symm, unitWord_ne h.be, ← hab]
          simp
        by_cases he : m = e
        · rw [he, unitWord_self, unitWord_ne h.ae.symm, unitWord_ne h.be.symm, ← hae]
          simp
        · exact absurd ⟨ha, hb, he⟩ hm
    rw [hexp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hall, ?_⟩))
      (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨?_, ?_⟩))
    · refine (wt_le_card {a, b, e} fun k hk => ?_).trans Finset.card_le_three
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [Pi.add_apply, Pi.add_apply, unitWord_ne hk.1, unitWord_ne hk.2.1,
        unitWord_ne hk.2.2, add_zero, add_zero]
    · obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2
      exact hidle i h1 h2 h3
    · refine (wt_le_card {i} fun k hk => ?_).trans (by simp)
      exact unitWord_ne fun h => hk (Finset.mem_singleton.mpr h)
  · by_contra hlt
    rw [not_le] at hlt
    have hle : Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ dualOrder C} ≤
        LinearMap.ker (LinearMap.proj (R := ZMod 2) (φ := fun _ : ι => ZMod 2) a) := by
      refine Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr ?_
      show v a = 0
      by_contra ha
      have hb : v b ≠ 0 := by rwa [← h.dual_eq hv.1]
      have he : v e ≠ 0 := by rwa [← h.swap_be.dual_eq hv.1]
      have hsub : ({a, b, e} : Finset ι) ⊆ diffSites v 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [mem_supp]
        rcases hi with rfl | rfl | rfl <;> assumption
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_eq_three.mpr ⟨a, b, e, h.ab, h.ae, h.be, rfl⟩] at h1
      have h2 : (diffSites v 0).card ≤ dualOrder C := hv.2
      omega
    rw [dualOrder_spec] at hle
    have h1 : (unitWord a + unitWord b + unitWord e : Word ι) a = 0 :=
      LinearMap.mem_ker.mp (hle hall)
    rw [Pi.add_apply, Pi.add_apply, unitWord_self, unitWord_ne h.ab, unitWord_ne h.ae,
      add_zero, add_zero] at h1
    exact z2_one_ne h1

end Pattern

/-- A reached code with the numerical `[3,2,2]` data has the explicit pattern. -/
theorem exists_pattern_of_carries {C : Code ι} (hR : Reached C) (hc : Carries322 C) :
    ∃ a b e, Pattern C a b e := by
  classical
  obtain ⟨hr, hact⟩ := hc
  let S : Set (Word ι) := {g | g ∈ C ∧ wt g ≤ spanWeight C ∧ Meets C g}
  have hspan : Submodule.span (ZMod 2) S = C := hR
  have hC : C ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hr
    omega
  obtain ⟨g, hg⟩ : S.Nonempty := by
    by_contra hne
    apply hC
    rw [← hspan, Set.not_nonempty_iff_eq_empty.mp hne, Submodule.span_empty]
  obtain ⟨g', hg', hne⟩ : ∃ g' ∈ S, g' ≠ g := by
    by_contra hall
    push Not at hall
    have hle : C ≤ Submodule.span (ZMod 2) {g} := by
      conv_lhs => rw [← hspan]
      exact Submodule.span_mono fun x hx => Set.mem_singleton_iff.mpr (hall x hx)
    have h1 := Submodule.finrank_mono hle
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc, hc0, _⟩ := exists_minWord hC
      obtain ⟨i, hi, _⟩ := hg.2.2 c hc hc0
      exact hi rfl
    have h2 := finrank_span_singleton (K := ZMod 2) hg0
    omega
  obtain ⟨c₀, hc₀, hc₀0, _⟩ := exists_minWord hC
  have hn : ∀ x, x ∈ S → x ≠ 0 := by
    rintro x hx rfl
    obtain ⟨i, hi, _⟩ := hx.2.2 c₀ hc₀ hc₀0
    exact hi rfl
  have hsum : g + g' ≠ 0 := by
    intro h
    apply hne
    funext i
    exact (z2_eq_of_add _ _ (congrFun h i)).symm
  have hsC : g + g' ∈ C := C.add_mem hg.1 hg'.1
  obtain ⟨i, hi, hi'⟩ := hg.2.2 g' hg'.1 (hn g' hg')
  obtain ⟨j, hj, hj'⟩ := hg.2.2 _ hsC hsum
  obtain ⟨k, hk, hk'⟩ := hg'.2.2 _ hsC hsum
  have one : ∀ {x : ZMod 2}, x ≠ 0 → x = 1 := fun h => zmod2_eq_one _ h
  have gi := one hi
  have g'i := one hi'
  have gj := one hj
  have g'k := one hk
  have g'j : g' j = 0 := by
    rcases z2_cases (g' j) with h | h
    · exact h
    · exact absurd (by rw [Pi.add_apply, gj, h, z2_add_self]) hj'
  have gk : g k = 0 := by
    rcases z2_cases (g k) with h | h
    · exact h
    · exact absurd (by rw [Pi.add_apply, g'k, h, z2_add_self]) hk'
  have hij : i ≠ j := fun h => hi' (by rw [h, g'j])
  have hik : i ≠ k := fun h => hi (by rw [h, gk])
  have hjk : j ≠ k := fun h => hj (by rw [h, gk])
  have hacteq : activeSites C = {i, j, k} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [mem_activeSites]
      rcases hm with rfl | rfl | rfl
      · exact ⟨g, hg.1, hi⟩
      · exact ⟨g, hg.1, hj⟩
      · exact ⟨g', hg'.1, hk⟩
    · rw [hact, Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩]
  have hidle : ∀ c ∈ C, ∀ m, m ≠ i → m ≠ j → m ≠ k → c m = 0 := by
    intro c hc m h1 h2 h3
    by_contra h
    have hm : m ∈ activeSites C := (mem_activeSites C m).mpr ⟨c, hc, h⟩
    rw [hacteq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h' | h' | h'
    · exact h1 h'
    · exact h2 h'
    · exact h3 h'
  -- `C` is spanned by `g` and `g'`
  have hCle : C ≤ Submodule.span (ZMod 2) {g, g'} := by
    have hle : Submodule.span (ZMod 2) {g, g'} ≤ C := by
      refine Submodule.span_le.mpr ?_
      rintro x (rfl | hx)
      · exact hg.1
      · rw [Set.mem_singleton_iff.mp hx]
        exact hg'.1
    have hli : LinearIndependent (ZMod 2) ![g, g'] := by
      refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
      have e1 := congrFun hst j
      have e2 := congrFun hst k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gj, g'j, gk, g'k, mul_one,
        mul_zero, add_zero, zero_add, Pi.zero_apply] at e1 e2
      exact ⟨e1, e2⟩
    have h2 := finrank_span_eq_card hli
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at h2
    exact (Submodule.eq_of_le_of_finrank_eq hle (h2.trans hr.symm)).ge
  refine ⟨i, j, k, hij, hik, hjk, fun x => ⟨fun hx => ⟨?_, hidle x hx⟩, ?_⟩⟩
  · obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp (hCle hx)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gi, g'i, gj, g'j, gk, g'k, mul_one,
      mul_zero, add_zero, zero_add]
    rw [add_assoc, z2_add_self]
  · rintro ⟨h1, h2⟩
    have hx : x = x j • g + x k • g' := by
      funext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases e1 : m = i
      · rw [e1, gi, g'i, mul_one, mul_one]
        rw [add_assoc] at h1
        exact z2_eq_of_add _ _ h1
      by_cases e2 : m = j
      · rw [e2, gj, g'j, mul_one, mul_zero, add_zero]
      by_cases e3 : m = k
      · rw [e3, gk, g'k, mul_one, mul_zero, zero_add]
      · rw [h2 m e1 e2 e3, hidle g hg.1 m e1 e2 e3, hidle g' hg'.1 m e1 e2 e3]
        simp
    rw [hx]
    exact C.add_mem (C.smul_mem _ hg.1) (C.smul_mem _ hg'.1)

theorem explicit_iff_pattern {C : Code ι} (h : Explicit322 C) : ∃ a b e, Pattern C a b e := by
  obtain ⟨a, b, e, h1, h2, h3, h4⟩ := h
  exact ⟨a, b, e, h1, h2, h3, h4⟩

theorem dual_le_of_not_carries {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C)
    (h : ¬ Carries322 C) : dualOrder C ≤ spanWeight C := by
  rcases dual_or_explicit hC hR with h1 | h1
  · exact h1
  · obtain ⟨a, b, e, hp⟩ := explicit_iff_pattern h1
    exact absurd hp.carries h

end Nightfall.GeometryOfStatistics
