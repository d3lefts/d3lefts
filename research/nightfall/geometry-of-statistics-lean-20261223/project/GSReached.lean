import GSExactStatements
import GSAux
import OrderMain

/-! Theorem 3.8. The dual words of low weight of a reached code. -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The word with a single one. -/
def unitWord (j : ι) : Word ι := fun k => if k = j then 1 else 0

theorem unitWord_self (j : ι) : unitWord j j = 1 := if_pos rfl

theorem unitWord_ne {i j : ι} (h : i ≠ j) : unitWord j i = 0 := if_neg h

theorem sum_unitWord (j : ι) (c : Word ι) : ∑ i, unitWord j i * c i = c j := by
  rw [Finset.sum_eq_single j]
  · rw [unitWord_self, one_mul]
  · intro i _ hi
    rw [unitWord_ne hi, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem wt_le_card {x : Word ι} (S : Finset ι) (h : ∀ i, i ∉ S → x i = 0) :
    wt x ≤ S.card := by
  refine Finset.card_le_card fun i hi => ?_
  by_contra hn
  exact (mem_supp x i).mp hi (h i hn)

theorem two_le_wt {x : Word ι} {i j : ι} (hij : i ≠ j) (hi : x i ≠ 0) (hj : x j ≠ 0) :
    2 ≤ wt x :=
  Finset.one_lt_card.mpr ⟨i, (mem_supp x i).mpr hi, j, (mem_supp x j).mpr hj, hij⟩

/-- Restriction of a word to a set of sites, extended by zero. -/
def cut (T : Finset ι) : Word ι →ₗ[ZMod 2] Word ι where
  toFun x := fun i => if i ∈ T then x i else 0
  map_add' a b := by
    funext i
    by_cases h : i ∈ T <;> simp [h]
  map_smul' t a := by
    funext i
    by_cases h : i ∈ T <;> simp [h]

theorem exists_factor {C : Code ι} {T : Finset ι}
    (hT : Set.InjOn (restrictWord T) (C : Set (Word ι))) (j : ι) :
    ∃ u : Word ι, (∀ i, i ∉ T → u i = 0) ∧ ∀ c ∈ C, ∑ i, u i * c i = c j := by
  let R : C →ₗ[ZMod 2] Word ι := (cut T).comp C.subtype
  have hR : LinearMap.ker R = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun a b hab => ?_
    refine Subtype.ext (hT a.2 b.2 ?_)
    funext i
    have h := congrFun hab (i : ι)
    have h' : (if (i : ι) ∈ T then (a : Word ι) i else 0) =
        if (i : ι) ∈ T then (b : Word ι) i else 0 := h
    rw [if_pos i.2, if_pos i.2] at h'
    exact h'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective R hR
  let f : Word ι →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj j).comp (C.subtype.comp g)
  refine ⟨fun i => if i ∈ T then f (fun k => if i = k then 1 else 0) else 0,
    fun i hi => if_neg hi, fun c hc => ?_⟩
  have h1 : f (cut T c) = c j := by
    have h := LinearMap.congr_fun hg ⟨c, hc⟩
    have h2 : g (cut T c) = ⟨c, hc⟩ := h
    show (g (cut T c) : Word ι) j = c j
    rw [h2]
  refine Eq.trans ?_ h1
  rw [LinearMap.pi_apply_eq_sum_univ f (cut T c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if i ∈ T then f (fun k => if i = k then 1 else 0) else 0) * c i =
    (if i ∈ T then c i else 0) * f (fun k => if i = k then 1 else 0)
  by_cases h : i ∈ T
  · rw [if_pos h, if_pos h, mul_comm]
  · rw [if_neg h, if_neg h, zero_mul, zero_mul]

theorem fund_mem {C : Code ι} {u : Word ι} {j : ι}
    (h : ∀ c ∈ C, ∑ i, u i * c i = c j) : unitWord j + u ∈ dualCode C := by
  intro c hc
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [h c hc, sum_unitWord, z2_add_self]

/-- The dual is spanned by the fundamental words and the dual words inside `T`. -/
theorem dual_le_of {C : Code ι} {T : Finset ι} (L : Code ι) (u : ι → Word ι)
    (hu0 : ∀ j i, i ∉ T → u j i = 0) (hu : ∀ j, ∀ c ∈ C, ∑ i, u j i * c i = c j)
    (h1 : ∀ j, j ∉ T → unitWord j + u j ∈ L)
    (h2 : ∀ w ∈ dualCode C, (∀ i, i ∉ T → w i = 0) → w ∈ L) : dualCode C ≤ L := by
  intro v hv
  let s : Word ι := ∑ j ∈ Tᶜ, v j • (unitWord j + u j)
  have hsL : s ∈ L :=
    Submodule.sum_mem _ fun j hj => L.smul_mem _ (h1 j (Finset.mem_compl.mp hj))
  have hsD : s ∈ dualCode C :=
    Submodule.sum_mem _ fun j _ => (dualCode C).smul_mem _ (fund_mem (hu j))
  have hr : v - s ∈ L := by
    refine h2 _ ((dualCode C).sub_mem hv hsD) fun i hi => ?_
    have hsi : s i = v i := by
      show (∑ j ∈ Tᶜ, v j • (unitWord j + u j)) i = v i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.add_apply, unitWord_self, hu0 i i hi, add_zero, smul_eq_mul,
          mul_one]
      · intro j _ hj
        rw [Pi.smul_apply, Pi.add_apply, unitWord_ne (Ne.symm hj), hu0 j i hi, add_zero,
          smul_zero]
      · intro h
        exact absurd (Finset.mem_compl.mpr hi) h
    rw [Pi.sub_apply, hsi, sub_self]
  have h := L.add_mem hr hsL
  rwa [sub_add_cancel] at h

/-- If no nonzero dual word lives on `T`, every pattern on `T` is seen by a codeword. -/
theorem exists_pattern {C : Code ι} {T : Finset ι}
    (h0 : ∀ w ∈ dualCode C, (∀ i, i ∉ T → w i = 0) → w = 0) (p : Word ι) :
    ∃ y ∈ C, ∀ i ∈ T, y i = p i := by
  let W : Code ι :=
    { carrier := {w | ∀ i ∈ T, w i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by
        rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
      smul_mem' := fun t a ha i hi => by
        rw [Pi.smul_apply, ha i hi, smul_zero] }
  have hmem : p ∈ C ⊔ W := by
    by_contra hnot
    obtain ⟨u, hu, hne⟩ := exists_sep (C ⊔ W) hnot
    have huD : u ∈ dualCode C := fun c hc => hu c (Submodule.mem_sup_left hc)
    have huT : ∀ i, i ∉ T → u i = 0 := by
      intro i hi
      have hw : unitWord i ∈ W := fun j hj => unitWord_ne fun h => hi (h ▸ hj)
      have h := hu _ (Submodule.mem_sup_right hw)
      rw [← sum_unitWord i u, ← h]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    apply hne
    rw [h0 u huD huT]
    simp
  obtain ⟨c, hc, w, hw, hcw⟩ := Submodule.mem_sup.mp hmem
  have hw' : ∀ i ∈ T, w i = 0 := hw
  refine ⟨c, hc, fun i hi => ?_⟩
  rw [← hcw, Pi.add_apply, hw' i hi, add_zero]

/-- The explicit form of the `[3,2,2]` pattern. -/
def Explicit322 (C : Code ι) : Prop :=
  ∃ a b e : ι, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ ∀ x : Word ι, x ∈ C ↔
    (x a + x b + x e = 0 ∧ ∀ i, i ≠ a → i ≠ b → i ≠ e → x i = 0)

theorem sum_ones {T : Finset ι} {v c : Word ι} (h1 : ∀ i ∈ T, v i = 1)
    (h0 : ∀ i, i ∉ T → v i = 0) : ∑ i, v i * c i = ∑ i ∈ T, c i := by
  rw [← Finset.sum_subset (Finset.subset_univ T)
    (fun i _ hi => by rw [h0 i hi, zero_mul])]
  exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi, one_mul]

/-- Either the dual does not bind, or the code is the even-weight code on three sites. -/
theorem dual_or_explicit {C : Code ι} (hC : C ≠ ⊥) (hR : Reached C) :
    dualOrder C ≤ spanWeight C ∨ Explicit322 C := by
  classical
  by_cases hle : dualOrder C ≤ spanWeight C
  · exact Or.inl hle
  right
  let S : Set (Word ι) := {g | g ∈ C ∧ wt g ≤ spanWeight C ∧ Meets C g}
  have hspan : Submodule.span (ZMod 2) S = C := hR
  obtain ⟨g, hgC, hgw, hgm⟩ : S.Nonempty := by
    by_contra hne
    apply hC
    rw [← hspan, Set.not_nonempty_iff_eq_empty.mp hne, Submodule.span_empty]
  set s := spanWeight C with hs
  set T := diffSites g 0 with hTdef
  have hTc : T.card ≤ s := hgw
  have hgT : ∀ i ∈ T, g i = 1 := fun i hi => zmod2_eq_one _ ((mem_supp g i).mp hi)
  have hgT0 : ∀ i, i ∉ T → g i = 0 := by
    intro i hi
    by_contra h
    exact hi ((mem_supp g i).mpr h)
  have hinj : Set.InjOn (restrictWord T) (C : Set (Word ι)) := injOn_of_meets hgm
  choose u hu0 hu using fun j => exists_factor hinj j
  let L : Code ι := Submodule.span (ZMod 2) {v | v ∈ dualCode C ∧ wt v ≤ s}
  have hLmem : ∀ v ∈ dualCode C, wt v ≤ s → v ∈ L :=
    fun v hv hw => Submodule.subset_span ⟨hv, hw⟩
  have hLne : ¬ dualCode C ≤ L := by
    intro h
    exact hle (Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun v hv => hv.1) h))
  obtain ⟨j₀, hj₀, hbad⟩ : ∃ j, j ∉ T ∧ unitWord j + u j ∉ L := by
    by_contra hall
    push Not at hall
    exact hLne (dual_le_of L u hu0 hu hall
      fun w hw hwT => hLmem w hw ((wt_le_card T hwT).trans hTc))
  have hf₀ : unitWord j₀ + u j₀ ∈ dualCode C := fund_mem (hu j₀)
  -- the bad circuit is full
  have hfull : T.card = s ∧ ∀ i ∈ T, u j₀ i = 1 := by
    have hlt : s < wt (unitWord j₀ + u j₀) := by
      by_contra h
      exact hbad (hLmem _ hf₀ (not_lt.mp h))
    have h1 : wt (unitWord j₀ + u j₀) ≤ (insert j₀ (diffSites (u j₀) 0)).card := by
      refine wt_le_card _ fun i hi => ?_
      rw [Finset.mem_insert, not_or] at hi
      have h2 : u j₀ i = 0 := by
        by_contra h
        exact hi.2 ((mem_supp _ i).mpr h)
      rw [Pi.add_apply, unitWord_ne hi.1, h2, add_zero]
    have h2 := Finset.card_insert_le j₀ (diffSites (u j₀) 0)
    have hsub : diffSites (u j₀) 0 ⊆ T := by
      intro i hi
      by_contra h
      exact (mem_supp _ i).mp hi (hu0 j₀ i h)
    have h3 := Finset.card_le_card hsub
    have heq : diffSites (u j₀) 0 = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨by omega, fun i hi => ?_⟩
    rw [← heq] at hi
    exact zmod2_eq_one _ ((mem_supp _ i).mp hi)
  obtain ⟨hcard, hone⟩ := hfull
  -- no nonzero dual word lives on `T`
  have hnone : ∀ w ∈ dualCode C, (∀ i, i ∉ T → w i = 0) → w = 0 := by
    intro w hw hwT
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hi₀' : w i₀ = 1 := zmod2_eq_one _ hi₀
    have hi₀T : i₀ ∈ T := by
      by_contra h
      exact hi₀ (hwT i₀ h)
    have h1 : wt (unitWord j₀ + u j₀ + w) ≤ s := by
      refine (wt_le_card (insert j₀ (T.erase i₀)) fun i hi => ?_).trans ?_
      · rw [Finset.mem_insert, not_or, Finset.mem_erase, not_and] at hi
        rw [Pi.add_apply, Pi.add_apply, unitWord_ne hi.1, zero_add]
        by_cases h : i = i₀
        · rw [h, hone i₀ hi₀T, hi₀', z2_add_self]
        · rw [hu0 j₀ i (hi.2 h), hwT i (hi.2 h), add_zero]
      · have h2 := Finset.card_insert_le j₀ (T.erase i₀)
        have h3 := Finset.card_erase_of_mem hi₀T
        have h4 := Finset.card_pos.mpr ⟨i₀, hi₀T⟩
        omega
    apply hbad
    have h5 := L.sub_mem (hLmem _ ((dualCode C).add_mem hf₀ hw) h1)
      (hLmem w hw ((wt_le_card T hwT).trans hTc))
    rwa [add_sub_cancel_right] at h5
  -- every other circuit is empty or full
  have hdich : ∀ m, m ∉ T → u m = 0 ∨ ∀ i ∈ T, u m i = 1 := by
    intro m hm
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hne, hnf⟩ := hcon
    push Not at hnf
    obtain ⟨i₁, hi₁T, hi₁⟩ := hnf
    have hi₁0 : u m i₁ = 0 := (z2_cases _).resolve_right hi₁
    obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hne
    have hi₂1 : u m i₂ = 1 := zmod2_eq_one _ hi₂
    have hi₂T : i₂ ∈ T := by
      by_contra h
      exact hi₂ (hu0 m i₂ h)
    obtain ⟨i₃, hi₃T, hi₃1, h23⟩ : ∃ i₃ ∈ T, u m i₃ = 1 ∧ i₃ ≠ i₂ := by
      by_contra hall
      push Not at hall
      have h := hu m g hgC
      rw [hgT0 m hm, Finset.sum_eq_single i₂] at h
      · rw [hi₂1, hgT i₂ hi₂T, one_mul] at h
        exact z2_one_ne h
      · intro i _ hi
        by_cases hiT : i ∈ T
        · rcases z2_cases (u m i) with h0 | h1
          · rw [h0, zero_mul]
          · exact absurd (hall i hiT h1) hi
        · rw [hu0 m i hiT, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i₂) h
    have hfm : unitWord m + u m ∈ dualCode C := fund_mem (hu m)
    have h1 : wt (unitWord m + u m) ≤ s := by
      refine (wt_le_card (insert m (T.erase i₁)) fun i hi => ?_).trans ?_
      · rw [Finset.mem_insert, not_or, Finset.mem_erase, not_and] at hi
        rw [Pi.add_apply, unitWord_ne hi.1, zero_add]
        by_cases h : i = i₁
        · rw [h, hi₁0]
        · exact hu0 m i (hi.2 h)
      · have h2 := Finset.card_insert_le m (T.erase i₁)
        have h3 := Finset.card_erase_of_mem hi₁T
        have h4 := Finset.card_pos.mpr ⟨i₁, hi₁T⟩
        omega
    have h2 : wt (unitWord j₀ + u j₀ + (unitWord m + u m)) ≤ s := by
      refine (wt_le_card (insert j₀ (insert m ((T.erase i₂).erase i₃))) fun i hi => ?_).trans ?_
      · simp only [Finset.mem_insert, not_or, Finset.mem_erase, not_and] at hi
        obtain ⟨h1, h2, h3⟩ := hi
        rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, unitWord_ne h1, unitWord_ne h2,
          zero_add, zero_add]
        by_cases e3 : i = i₃
        · rw [e3, hone i₃ hi₃T, hi₃1, z2_add_self]
        · by_cases e2 : i = i₂
          · rw [e2, hone i₂ hi₂T, hi₂1, z2_add_self]
          · have hiT := h3 e3 e2
            rw [hu0 j₀ i hiT, hu0 m i hiT, add_zero]
      · have a1 := Finset.card_insert_le j₀ (insert m ((T.erase i₂).erase i₃))
        have a2 := Finset.card_insert_le m ((T.erase i₂).erase i₃)
        have hi₃' : i₃ ∈ T.erase i₂ := Finset.mem_erase.mpr ⟨h23, hi₃T⟩
        have a3 := Finset.card_erase_of_mem hi₃'
        have a4 := Finset.card_erase_of_mem hi₂T
        have a5 := Finset.card_pos.mpr ⟨i₃, hi₃'⟩
        omega
    apply hbad
    have h5 := L.sub_mem (hLmem _ ((dualCode C).add_mem hf₀ hfm) h2) (hLmem _ hfm h1)
    rwa [add_sub_cancel_right] at h5
  -- two sites in `T`
  obtain ⟨i₁, hi₁⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := wt_pos (x := g) (by
      rintro rfl
      obtain ⟨c, hc, hc0, _⟩ := exists_minWord hC
      obtain ⟨i, hi, _⟩ := hgm c hc hc0
      exact hi rfl)
    have h2 : wt g = 0 := by
      show (diffSites g 0).card = 0
      rw [← hTdef, h, Finset.card_empty]
    omega
  have hsumT : ∀ c ∈ C, c j₀ = ∑ i ∈ T, c i := by
    intro c hc
    rw [← hu j₀ c hc]
    exact sum_ones hone (hu0 j₀)
  obtain ⟨i₂, hi₂, h12⟩ : ∃ i₂ ∈ T, i₂ ≠ i₁ := by
    by_contra hall
    push Not at hall
    have h := hsumT g hgC
    rw [hgT0 j₀ hj₀, Finset.sum_eq_single_of_mem i₁ hi₁
      (fun i hi hne => absurd (hall i hi) hne), hgT i₁ hi₁] at h
    exact z2_one_ne h.symm
  -- a second word of the reaching family
  obtain ⟨g', ⟨hg'C, hg'w, hg'm⟩, hne⟩ : ∃ g' ∈ S, g' ≠ g := by
    by_contra hall
    push Not at hall
    obtain ⟨y, hyC, hy⟩ := exists_pattern hnone (unitWord i₁)
    rw [← hspan] at hyC
    have h1 : y ∈ Submodule.span (ZMod 2) {g} :=
      Submodule.span_mono (fun x hx => Set.mem_singleton_iff.mpr (hall x hx)) hyC
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    have e1 := hy i₁ hi₁
    have e2 := hy i₂ hi₂
    rw [← ha, Pi.smul_apply, hgT i₁ hi₁, unitWord_self, smul_eq_mul, mul_one] at e1
    rw [← ha, Pi.smul_apply, hgT i₂ hi₂, unitWord_ne h12, smul_eq_mul, mul_one, e1] at e2
    exact z2_one_ne e2
  obtain ⟨z, hzT, hz⟩ : ∃ z ∈ T, g' z = 0 := by
    by_contra hall
    push Not at hall
    refine hne (hinj hg'C hgC ?_)
    funext i
    show g' i = g i
    rw [hgT i i.2, zmod2_eq_one _ (hall i i.2)]
  have hoff : ∀ y ∈ C, ∀ m, m ∉ T → y m = 0 ∨ y m = ∑ i ∈ T, y i := by
    intro y hy m hm
    rcases hdich m hm with h | h
    · left
      rw [← hu m y hy, h]
      simp
    · right
      rw [← hu m y hy]
      exact sum_ones h (hu0 m)
  have huniq : ∀ i ∈ T, i ≠ z → g' i = 1 := by
    intro z' hz'T hzz
    by_contra hz'
    have hz'0 : g' z' = 0 := (z2_cases _).resolve_right hz'
    obtain ⟨y, hyC, hy⟩ := exists_pattern hnone (unitWord z + unitWord z')
    have hsum : ∑ i ∈ T, y i = 0 := by
      rw [Finset.sum_congr rfl hy]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem z hzT (fun i _ h => unitWord_ne h),
        Finset.sum_eq_single_of_mem z' hz'T (fun i _ h => unitWord_ne h),
        unitWord_self, unitWord_self, z2_add_self]
    have hyz : y z = 1 := by
      rw [hy z hzT, Pi.add_apply, unitWord_self, unitWord_ne (Ne.symm hzz), add_zero]
    obtain ⟨i, hgi, hyi⟩ := hg'm y hyC (fun h => z2_one_ne (by rw [← hyz, h]; rfl))
    by_cases hiT : i ∈ T
    · rw [hy i hiT, Pi.add_apply] at hyi
      by_cases e1 : i = z
      · exact hgi (by rw [e1, hz])
      · by_cases e2 : i = z'
        · exact hgi (by rw [e2, hz'0])
        · exact hyi (by rw [unitWord_ne e1, unitWord_ne e2, add_zero])
    · rcases hoff y hyC i hiT with h | h
      · exact hyi h
      · exact hyi (h.trans hsum)
  -- the full columns see `g'`
  have hsg' : ∑ i ∈ T, g' i = 1 := by
    have h1 := hsumT g hgC
    rw [hgT0 j₀ hj₀, ← Finset.add_sum_erase T g hzT, hgT z hzT] at h1
    rw [← Finset.add_sum_erase T g' hzT, hz, zero_add,
      Finset.sum_congr rfl (fun i hi => (huniq i (Finset.mem_of_mem_erase hi)
        (Finset.ne_of_mem_erase hi)).trans (hgT i (Finset.mem_of_mem_erase hi)).symm)]
    exact (z2_eq_of_add _ _ h1.symm).symm
  have hzero : ∀ m, m ∉ T → m ≠ j₀ → u m = 0 := by
    intro m hm hmj
    rcases hdich m hm with h | h
    · exact h
    exfalso
    have hm1 : g' m = 1 := by
      rw [← hu m g' hg'C, sum_ones h (hu0 m), hsg']
    have hj1 : g' j₀ = 1 := by rw [hsumT g' hg'C, hsg']
    have hsub : insert j₀ (insert m (T.erase z)) ⊆ diffSites g' 0 := by
      intro i hi
      rw [mem_supp]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hj1]; exact z2_one_ne
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hm1]; exact z2_one_ne
      · rw [huniq i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)]
        exact z2_one_ne
    have h1 := Finset.card_le_card hsub
    have hmz : m ∉ T.erase z := fun h => hm (Finset.mem_of_mem_erase h)
    have hjz : j₀ ∉ insert m (T.erase z) := by
      rw [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hmj, fun h => hj₀ (Finset.mem_of_mem_erase h)⟩
    rw [Finset.card_insert_of_notMem hjz, Finset.card_insert_of_notMem hmz,
      Finset.card_erase_of_mem hzT] at h1
    have h2 : (diffSites g' 0).card ≤ s := hg'w
    have h3 := Finset.card_pos.mpr ⟨z, hzT⟩
    omega
  have hidle : ∀ c ∈ C, ∀ m, m ∉ T → m ≠ j₀ → c m = 0 := by
    intro c hc m hm hmj
    rw [← hu m c hc, hzero m hm hmj]
    simp
  -- the words of weight two span, so `T` has two sites
  have hs2 : s ≤ 2 := by
    refine Nat.sInf_le (le_antisymm (Submodule.span_le.mpr fun c hc => hc.1) ?_)
    intro c hc
    have hpair : ∀ i ∈ T, unitWord i + unitWord j₀ ∈ C := by
      intro i hi
      obtain ⟨y, hyC, hy⟩ := exists_pattern hnone (unitWord i)
      have : unitWord i + unitWord j₀ = y := by
        funext m
        rw [Pi.add_apply]
        by_cases hm : m ∈ T
        · rw [hy m hm, unitWord_ne (j := j₀) (fun h => hj₀ (h ▸ hm)), add_zero]
        · have hmi : m ≠ i := fun h => hm (h ▸ hi)
          rw [unitWord_ne hmi, zero_add]
          by_cases hmj : m = j₀
          · rw [hmj, unitWord_self, hsumT y hyC, Finset.sum_congr rfl hy,
              Finset.sum_eq_single_of_mem i hi (fun k _ h => unitWord_ne h), unitWord_self]
          · rw [unitWord_ne hmj, hidle y hyC m hm hmj]
      rw [this]
      exact hyC
    have hexp : c = ∑ i ∈ T, c i • (unitWord i + unitWord j₀) := by
      funext m
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← hsumT c hc]
      by_cases hm : m ∈ T
      · rw [Finset.sum_eq_single_of_mem m hm
          (fun k _ h => by rw [unitWord_ne (Ne.symm h), mul_zero]), unitWord_self, mul_one,
          unitWord_ne (j := j₀) (fun h => hj₀ (h ▸ hm)), mul_zero, add_zero]
      · rw [Finset.sum_eq_zero
          (fun k hk => by rw [unitWord_ne (i := m) (j := k) (fun h => hm (h ▸ hk)), mul_zero]), zero_add]
        by_cases hmj : m = j₀
        · rw [hmj, unitWord_self, mul_one]
        · rw [unitWord_ne hmj, mul_zero, hidle c hc m hm hmj]
    rw [hexp]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨hpair i hi, ?_⟩)
    refine (wt_le_card {i, j₀} fun k hk => ?_).trans Finset.card_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [Pi.add_apply, unitWord_ne hk.1, unitWord_ne hk.2, add_zero]
  have hT2 : T = {i₁, i₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hi₁
      · rw [Finset.mem_singleton.mp hi]
        exact hi₂
    · rw [Finset.card_pair (Ne.symm h12)]
      omega
  have hj1 : i₁ ≠ j₀ := fun h => hj₀ (h ▸ hi₁)
  have hj2 : i₂ ≠ j₀ := fun h => hj₀ (h ▸ hi₂)
  have hsum2 : ∀ c ∈ C, c j₀ = c i₁ + c i₂ := by
    intro c hc
    rw [hsumT c hc, hT2, Finset.sum_pair (Ne.symm h12)]
  have hnT : ∀ i, i ≠ i₁ → i ≠ i₂ → i ∉ T := by
    intro i h1 h2 h
    rw [hT2] at h
    rcases Finset.mem_insert.mp h with h | h
    · exact h1 h
    · exact h2 (Finset.mem_singleton.mp h)
  refine ⟨i₁, i₂, j₀, Ne.symm h12, hj1, hj2, fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [hsum2 x hx, z2_add_self]
  · intro i h1 h2 h3
    exact hidle x hx i (hnT i h1 h2) h3
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hyC, hy⟩ := exists_pattern hnone x
    have : x = y := by
      funext m
      by_cases hm : m ∈ T
      · exact (hy m hm).symm
      · by_cases hmj : m = j₀
        · rw [hmj, hsum2 y hyC, hy i₁ hi₁, hy i₂ hi₂]
          exact z2_third _ _ _ h1
        · rw [hidle y hyC m hm hmj]
          exact h2 m (fun h => hm (h ▸ hi₁)) (fun h => hm (h ▸ hi₂)) hmj
    rw [this]
    exact hyC

end Nightfall.GeometryOfStatistics
