import DRS3

/-! # Section 3: proofs -/

open MeasureTheory ProbabilityTheory

namespace Nightfall.Realization

variable {S : Type}

theorem HistTree.node_nil (T : HistTree S) : T.Node [] := IsNode.nil

theorem HistTree.node_snoc_iff (T : HistTree S) {h : List S} {e : S} :
    T.Node (h ++ [e]) ↔ T.Node h ∧ h.length < T.N ∧ e ∈ T.next h := by
  constructor
  · intro H
    unfold HistTree.Node at H
    generalize hg : h ++ [e] = g at H
    cases H with
    | nil => simp at hg
    | @snoc h' e' h1 h2 h3 =>
      obtain ⟨rfl, h5⟩ := List.append_inj' hg rfl
      obtain rfl : e = e' := by simpa using h5
      exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact IsNode.snoc h1 h2 h3

theorem HistTree.node_prefix (T : HistTree S) (h : List S) :
    ∀ u : List S, T.Node (h ++ u) → T.Node h := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro H; simpa using H
  | append_singleton u e ih =>
    intro H
    rw [← List.append_assoc] at H
    exact ih (T.node_snoc_iff.1 H).1

theorem HistTree.node_length (T : HistTree S) {h : List S} (H : T.Node h) : h.length ≤ T.N := by
  unfold HistTree.Node at H
  induction H with
  | nil => simp
  | snoc h1 h2 h3 ih => simpa using h2

theorem HistTree.mem_Omega (T : HistTree S) {h u : List S} {m : ℕ} (hh : T.Node h) :
    u ∈ T.Omega h m ↔ u.length = m ∧ T.Node (h ++ u) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : u = [] := List.length_eq_zero_iff.1 h1
      subst this; simpa using hh
    · have := h2 m hm le_rfl
      rwa [List.take_of_length_le h1.le] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k _ _ => ?_⟩
    apply T.node_prefix _ (u.drop k)
    rwa [List.append_assoc, List.take_append_drop]

open Classical in
/-- The continuation words as a finite set. -/
noncomputable def HistTree.contF (T : HistTree S) : ℕ → List S → Finset (List S)
  | 0, _ => {[]}
  | m + 1, h => (T.next h).biUnion fun e => (T.contF m (h ++ [e])).image (List.cons e)

theorem HistTree.mem_contF (T : HistTree S) : ∀ (m : ℕ) (h u : List S), T.Node h →
    h.length + m ≤ T.N → (u ∈ T.contF m h ↔ u ∈ T.Omega h m) := by
  intro m
  induction m with
  | zero =>
    intro h u hh _
    rw [T.mem_Omega hh]
    simp only [HistTree.contF, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simpa using hh
    · exact fun H => H.1
  | succ m ih =>
    intro h u hh hm
    rw [T.mem_Omega hh]
    simp only [HistTree.contF, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨e, he, u', hu', rfl⟩
      have hn : T.Node (h ++ [e]) := T.node_snoc_iff.2 ⟨hh, by omega, he⟩
      rw [ih _ _ hn (by simp; omega), T.mem_Omega hn] at hu'
      refine ⟨by simp [hu'.1], ?_⟩
      simpa using hu'.2
    · rintro ⟨h1, h2⟩
      cases u with
      | nil => simp at h1
      | cons e u' =>
        have h3 : T.Node ((h ++ [e]) ++ u') := by simpa using h2
        have hn := T.node_prefix _ _ h3
        refine ⟨e, (T.node_snoc_iff.1 hn).2.2, u', ?_, rfl⟩
        rw [ih _ _ hn (by simp; omega), T.mem_Omega hn]
        exact ⟨by simpa using h1, h3⟩

theorem HistTree.coe_contF (T : HistTree S) {m : ℕ} {h : List S} (hh : T.Node h)
    (hm : h.length + m ≤ T.N) : (T.contF m h : Set (List S)) = T.Omega h m := by
  ext u; exact T.mem_contF m h u hh hm

theorem HistKernel.cp_append {T : HistTree S} (K : HistKernel T) : ∀ (u₁ h u₂ : List S),
    K.cp h (u₁ ++ u₂) = K.cp h u₁ * K.cp (h ++ u₁) u₂ := by
  intro u₁
  induction u₁ with
  | nil => intro h u₂; simp [HistKernel.cp]
  | cons e u ih =>
    intro h u₂
    simp only [List.cons_append, HistKernel.cp, ih, List.append_assoc, List.nil_append]
    ring

theorem HistKernel.sum_contF {T : HistTree S} (K : HistKernel T) : ∀ (m : ℕ) (h : List S),
    T.Node h → h.length + m ≤ T.N → ∑ u ∈ T.contF m h, K.cp h u = 1 := by
  classical
  intro m
  induction m with
  | zero => intro h _ _; simp [HistTree.contF, HistKernel.cp]
  | succ m ih =>
    intro h hh hm
    simp only [HistTree.contF]
    rw [Finset.sum_biUnion]
    · have : ∀ e ∈ T.next h, ∑ u ∈ (T.contF m (h ++ [e])).image (List.cons e), K.cp h u =
          K.p h e := by
        intro e he
        have hn : T.Node (h ++ [e]) := T.node_snoc_iff.2 ⟨hh, by omega, he⟩
        rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).2)]
        simp only [HistKernel.cp]
        rw [← Finset.mul_sum, ih _ hn (by simp; omega), mul_one]
      rw [Finset.sum_congr rfl this]
      exact K.sum_one h hh (by omega)
    · intro e _ f _ hef
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hu'
      exact hef (List.cons.inj hb).1.symm

theorem HistKernel.cp_nonneg {T : HistTree S} (K : HistKernel T) : ∀ (u h : List S),
    T.Node (h ++ u) → 0 ≤ K.cp h u := by
  intro u
  induction u with
  | nil => intro h _; simp [HistKernel.cp]
  | cons e u ih =>
    intro h H
    have h3 : T.Node ((h ++ [e]) ++ u) := by simpa using H
    have hn := T.node_snoc_iff.1 (T.node_prefix _ _ h3)
    exact mul_nonneg (K.nonneg h hn.1 hn.2.1 e hn.2.2) (ih _ h3)

/-- The complete branch with a given word. -/
def HistTree.mkB (T : HistTree S) (v : List S) (h : T.Node v) (hl : v.length = T.N) : T.Branch :=
  ⟨v, h, hl⟩

theorem HistTree.finite_branch (T : HistTree S) : Finite T.Branch := by
  have h : (T.Omega [] T.N).Finite := by
    rw [← T.coe_contF T.node_nil (by simp)]; exact Finset.finite_toSet _
  have := h.to_subtype
  refine Finite.of_injective (β := T.Omega [] T.N)
    (fun ω => ⟨ω.1, (T.mem_Omega T.node_nil).2 ⟨ω.2.2, by simpa using ω.2.1⟩⟩) ?_
  intro a b hab
  exact Subtype.ext (congrArg (fun x : T.Omega [] T.N => x.1) hab)

theorem HistKernel.w_append {T : HistTree S} (K : HistKernel T) (h u : List S) :
    K.w (h ++ u) = K.w h * K.cp h u := by
  have := K.cp_append h [] u
  simpa [HistKernel.w] using this

theorem HistKernel.law_singleton {T : HistTree S} (K : HistKernel T) (ω : T.Branch) :
    K.law {ω} = ENNReal.ofReal (K.w ω.1) := by
  have := T.finite_branch
  have := Fintype.ofFinite T.Branch
  classical
  rw [HistKernel.law, Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_eq_single ω]
  · simp
  · intro b hb
    simp [hb]

theorem HistKernel.law_apply {T : HistTree S} (K : HistKernel T) {v : List S} (hv : T.Node v)
    (P : List S → Prop) :
    K.law {ω | v <+: ω.1 ∧ P ω.1} = ENNReal.ofReal
      (K.w v * ∑ᶠ u ∈ {u | u ∈ T.Omega v (T.N - v.length) ∧ P (v ++ u)}, K.cp v u) := by
  classical
  have := T.finite_branch
  have := Fintype.ofFinite T.Branch
  have hl := T.node_length hv
  have hset : {u | u ∈ T.Omega v (T.N - v.length) ∧ P (v ++ u)} =
      ((T.contF (T.N - v.length) v).filter fun u => P (v ++ u) : Finset (List S)) := by
    ext u
    simp only [Set.mem_setOf_eq, Finset.coe_filter]
    rw [T.mem_contF _ _ _ hv (by omega)]
  rw [hset, finsum_mem_coe_finset, Finset.mul_sum]
  have h1 : K.law {ω | v <+: ω.1 ∧ P ω.1} =
      ∑ ω ∈ (Finset.univ.filter fun ω : T.Branch => v <+: ω.1 ∧ P ω.1),
        ENNReal.ofReal (K.w ω.1) := by
    have : ({ω | v <+: ω.1 ∧ P ω.1} : Set T.Branch) =
        ((Finset.univ.filter fun ω : T.Branch => v <+: ω.1 ∧ P ω.1 : Finset T.Branch) :
          Set T.Branch) := by ext; simp
    rw [this, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun ω _ => K.law_singleton ω
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    have hc : ∀ u ∈ (T.contF (T.N - v.length) v).filter fun u => P (v ++ u),
        u.length = T.N - v.length ∧ T.Node (v ++ u) := by
      intro u hu
      rw [Finset.mem_filter, T.mem_contF _ _ _ hv (by omega), T.mem_Omega hv] at hu
      exact hu.1
    refine Finset.sum_bij' (fun ω _ => ω.1.drop v.length)
      (fun u hu => T.mkB (v ++ u) (hc u hu).2 (by
        have := (hc u hu).1
        simp only [List.length_append, this]; omega)) ?_ ?_ ?_ ?_ ?_
    · intro ω hω
      obtain ⟨⟨u, hu⟩, hP⟩ := (Finset.mem_filter.1 hω).2
      rw [Finset.mem_filter, T.mem_contF _ _ _ hv (by omega), T.mem_Omega hv, ← hu]
      have h2 := ω.2
      rw [← hu] at h2
      simp only [List.drop_left]
      refine ⟨⟨?_, h2.1⟩, by rwa [hu]⟩
      have := h2.2
      simp at this; omega
    · intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.prefix_append _ _, (Finset.mem_filter.1 hu).2⟩
    · intro ω hω
      obtain ⟨⟨u, hu⟩, hP⟩ := (Finset.mem_filter.1 hω).2
      apply Subtype.ext
      show v ++ ω.1.drop v.length = ω.1
      rw [← hu, List.drop_left]
    · intro u hu; exact List.drop_left
    · intro ω hω
      obtain ⟨⟨u, hu⟩, hP⟩ := (Finset.mem_filter.1 hω).2
      rw [← K.w_append, ← hu, List.drop_left]
  · intro ω _
    exact K.cp_nonneg _ _ (by simpa using ω.2.1)

theorem HistKernel.law_cyl {T : HistTree S} (K : HistKernel T) {v : List S} (hv : T.Node v) :
    K.law (T.cyl v) = ENNReal.ofReal (K.w v) := by
  have := K.law_apply hv (fun _ => True)
  have hl := T.node_length hv
  simp only [and_true, Set.setOf_mem_eq] at this
  rw [HistTree.cyl, this, ← T.coe_contF hv (by omega), finsum_mem_coe_finset,
    K.sum_contF _ _ hv (by omega), mul_one]

theorem HistKernel.isProb {T : HistTree S} (K : HistKernel T) : IsProbabilityMeasure K.law := by
  constructor
  have := K.law_cyl T.node_nil
  have h2 : T.cyl [] = Set.univ := by ext; simp [HistTree.cyl]
  rw [h2] at this
  rw [this]; simp [HistKernel.w, HistKernel.cp]

theorem HistKernel.w_nonneg {T : HistTree S} (K : HistKernel T) {v : List S} (hv : T.Node v) :
    0 ≤ K.w v := K.cp_nonneg _ _ (by simpa using hv)

theorem HistKernel.cond_formula {T : HistTree S} (K : HistKernel T) {v : List S}
    (hw : 0 < K.w v) (hv : T.Node v) (B : Set T.Branch) {x : ℝ}
    (hB : K.law (T.cyl v ∩ B) = ENNReal.ofReal (K.w v * x)) :
    K.law[|T.cyl v] B = ENNReal.ofReal x := by
  rw [cond_apply MeasurableSet.of_discrete, hB, K.law_cyl hv, ENNReal.ofReal_mul hw.le, ← mul_assoc,
    ENNReal.inv_mul_cancel, one_mul]
  · simpa using hw
  · exact ENNReal.ofReal_ne_top

theorem proof_3_1 : claim_3_1 := by
  intro S T K
  refine ⟨?_, fun h u₁ u₂ => K.cp_append u₁ h u₂, ?_, ⟨K.isProb, fun v hv => K.law_cyl hv, ?_⟩, ?_⟩
  · intro h hh m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [← T.coe_contF hh hm]; exact Finset.finite_toSet _
    · intro u hu
      exact K.cp_nonneg _ _ ((T.mem_Omega hh).1 hu).2
    · rw [← T.coe_contF hh hm, finsum_mem_coe_finset]; exact K.sum_contF m h hh hm
  · intro h e f; simp [HistKernel.cp]
  · intro μ hμ
    have := T.finite_branch
    refine Measure.ext_of_singleton fun ω => ?_
    have h1 : T.cyl ω.1 = {ω} := by
      ext ω'
      simp only [HistTree.cyl, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro H
        exact Subtype.ext (H.eq_of_length (by rw [ω.2.2, ω'.2.2])).symm
      · rintro rfl; exact List.prefix_rfl
    rw [← h1, hμ _ ω.2.1, K.law_cyl ω.2.1]
  · intro h hh hw
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [cond_apply MeasurableSet.of_discrete]; simp
    · intro u hu
      have hu := (T.mem_Omega hh).1 hu
      have hl := T.node_length hh
      exact ⟨⟨h ++ u, hu.2, by simp [hu.1]; omega⟩, List.prefix_append _ _, rfl⟩
    · intro a _ b _ hab; exact List.append_cancel_left hab
    · rintro _ ⟨ω, ⟨u, hu⟩, rfl⟩
      refine ⟨u, (T.mem_Omega hh).2 ⟨?_, by rw [hu]; exact ω.2.1⟩, hu⟩
      have := ω.2.2
      rw [← hu] at this; simp at this; omega
    · intro ω u hu
      apply K.cond_formula hw hh
      have : T.cyl h ∩ {ω} = {ω} := by
        rw [Set.inter_eq_right]
        rintro _ rfl
        exact ⟨u, hu.symm⟩
      rw [this, K.law_singleton, hu, K.w_append]

theorem proof_3_2 : claim_3_2 := by
  classical
  refine ⟨fun S h A B => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [valuation]
  · simp [valuation]
  · simp [valuation]
  · intro S h h' e f hef hf
    refine ⟨?_, by simp only [valuation]; exact decide_eq_true hf⟩
    simp only [valuation, occurred, Set.mem_setOf_eq, decide_eq_false_iff_not]
    intro he
    have := List.prefix_of_prefix_length_le he hf (by simp)
    have := this.eq_of_length (by simp)
    exact hef (by simpa using this)
  · let T : HistTree Bool := ⟨1, fun _ => Finset.univ, fun _ _ _ => Finset.univ_nonempty⟩
    refine ⟨T, ⟨fun _ _ => 1 / 2, fun _ _ _ _ _ => by norm_num, fun _ _ _ => by
      simp [T]⟩, [], [true], false, T.node_nil, ?_, by simp [T], List.nil_prefix, ?_, rfl⟩
    · exact (T.node_snoc_iff (h := [])).2 ⟨T.node_nil, by simp [T], by simp [T]⟩
    · simp [valuation, occurred]

theorem proof_3_3 : claim_3_3 := by
  intro S T
  refine ⟨?_, fun h => List.prefix_rfl, fun h h' h1 h2 => ?_, fun h h' h'' h1 h2 => h1.trans h2,
    fun h => List.nil_prefix, fun h e => ⟨List.prefix_append _ _, by simp⟩,
    fun h u v H => List.append_cancel_left H, ?_⟩
  · have : {h | T.Node h} ⊆ ⋃ m ∈ Finset.range (T.N + 1), T.Omega [] m := by
      intro h hh
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨h.length, by have := T.node_length hh; omega,
        (T.mem_Omega T.node_nil).2 ⟨rfl, by simpa using hh⟩⟩
    refine Set.Finite.subset ?_ this
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m hm => ?_
    have : m < T.N + 1 := Finset.mem_range.1 hm
    rw [← T.coe_contF T.node_nil (by simp; omega)]
    exact Finset.finite_toSet _
  · exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
  · intro h e₁ e₂ _ _
    simp [HistTree.update]

/-! ### Proposition 3.4 -/

theorem HistTree.H_eq_iff (T : HistTree S) {h : List S} (hl : h.length ≤ T.N) :
    {ω | T.H h.length ω = h} = T.cyl h := by
  ext ω
  simp only [HistTree.H, HistTree.cyl, Set.mem_setOf_eq]
  rw [List.prefix_iff_eq_take]
  exact eq_comm

theorem HistKernel.step {T : HistTree S} (K : HistKernel T) {h : List S} (hh : T.Node h)
    (hl : h.length < T.N) (hw : 0 < K.w h) {e : S} (he : e ∈ T.next h) :
    K.law[|{ω | T.H h.length ω = h}] {ω | T.H (h.length + 1) ω = h ++ [e]} =
      ENNReal.ofReal (K.p h e) := by
  have hn : T.Node (h ++ [e]) := T.node_snoc_iff.2 ⟨hh, hl, he⟩
  have h1 : {ω | T.H (h.length + 1) ω = h ++ [e]} = T.cyl (h ++ [e]) := by
    have := T.H_eq_iff (h := h ++ [e]) (by simpa using hl)
    simpa using this
  rw [T.H_eq_iff hl.le, h1]
  apply K.cond_formula hw hh
  have : T.cyl h ∩ T.cyl (h ++ [e]) = T.cyl (h ++ [e]) := by
    rw [Set.inter_eq_right]
    intro ω hω
    exact (List.prefix_append _ _).trans hω
  rw [this, K.law_cyl hn, K.w_append]
  simp [HistKernel.cp]

theorem HistTree.markov (T : HistTree S) (μ : Measure T.Branch) (N : ℕ) :
    IsMarkovSeq μ N T.H := by
  intro n _ A hA x y h0
  have hle : (⨆ k ≤ n, MeasurableSpace.comap (T.H k) ⊤) ≤ MeasurableSpace.comap (T.H n) ⊤ := by
    refine iSup₂_le fun k hk => ?_
    have : T.H k = (fun l : List S => l.take k) ∘ T.H n := by
      funext ω
      simp [HistTree.H, List.take_take, Nat.min_eq_left hk]
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  obtain ⟨B, _, rfl⟩ := hle A hA
  by_cases hx : x ∈ B
  · have : T.H n ⁻¹' B ∩ {ω | T.H n ω = x} = {ω | T.H n ω = x} := by
      rw [Set.inter_eq_right]
      rintro ω rfl
      exact hx
    rw [this]
  · exfalso
    apply h0
    have : T.H n ⁻¹' B ∩ {ω | T.H n ω = x} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro h1 rfl
      exact hx h1
    rw [this, measure_empty]

/-- The tree of the counterexample: a free first step, a forced second step, a free third step. -/
def exTree : HistTree Bool where
  N := 3
  next h := if h.length = 1 then {false} else Finset.univ
  next_nonempty h _ _ := by split_ifs <;> simp

/-- The kernel of the counterexample: the third step depends on the first one. -/
noncomputable def exKernel : HistKernel exTree where
  p h e := if h.length = 0 then 1 / 2 else if h.length = 1 then 1 else
    if h.head? = some e then 1 / 4 else 3 / 4
  nonneg h _ _ e _ := by split_ifs <;> norm_num
  sum_one h _ hl := by
    have hl : h.length < 3 := hl
    match h, hl with
    | [], _ => simp [exTree]
    | [a], _ => simp [exTree]
    | [a, b], _ => cases a <;> simp [exTree] <;> norm_num

/-- The coarse map: it forgets the first step at the second node. -/
def exCoarse : List Bool → ℕ
  | [] => 0
  | [i] => if i then 1 else 2
  | [_, _] => 3
  | _ :: _ :: e :: _ => if e then 4 else 5

theorem ex_node2 (i : Bool) : exTree.Node [i, false] := by
  have h1 : exTree.Node ([] ++ [i]) :=
    exTree.node_snoc_iff.2 ⟨exTree.node_nil, by simp [exTree], by simp [exTree]⟩
  have h2 : exTree.Node ([i] ++ [false]) :=
    exTree.node_snoc_iff.2 ⟨h1, by simp [exTree], by simp [exTree]⟩
  exact h2

theorem ex_node3 (i j : Bool) : exTree.Node [i, false, j] :=
  (exTree.node_snoc_iff (h := [i, false])).2 ⟨ex_node2 i, by simp [exTree], by simp [exTree]⟩

theorem ex_len (i j : Bool) : [i, false, j].length = exTree.N := rfl

theorem ex_branch (ω : exTree.Branch) : ∃ i j, ω.1 = [i, false, j] := by
  obtain ⟨l, hn, hl⟩ := ω
  have hl : l.length = 3 := hl
  match l, hl with
  | [i, k, j], _ =>
    have h2 : exTree.Node ([i, k] ++ [j]) := hn
    have h3 : exTree.Node ([i] ++ [k]) := (exTree.node_snoc_iff.1 h2).1
    have h4 := (exTree.node_snoc_iff.1 h3).2.2
    have : k = false := by simpa [exTree] using h4
    subst this
    exact ⟨i, j, rfl⟩

theorem ex_w3 (i j : Bool) :
    exKernel.w [i, false, j] = 1 / 2 * (if i = j then 1 / 4 else 3 / 4) := by
  simp [HistKernel.w, HistKernel.cp, exKernel]

theorem ex_w2 (i : Bool) : exKernel.w [i, false] = 1 / 2 := by
  simp [HistKernel.w, HistKernel.cp, exKernel]

/-- The law of the example, as a sum over its four branches. -/
theorem ex_law (P : List Bool → Prop) [DecidablePred P] :
    (exKernel.law {ω | P ω.1}).toReal =
      (if P [true, false, true] then 1 / 8 else 0) + (if P [true, false, false] then 3 / 8 else 0) +
      (if P [false, false, true] then 3 / 8 else 0) +
      (if P [false, false, false] then 1 / 8 else 0) := by
  have := exTree.finite_branch
  have := Fintype.ofFinite exTree.Branch
  have := exKernel.isProb
  let b : Bool × Bool → exTree.Branch := fun p =>
    exTree.mkB [p.1, false, p.2] (ex_node3 p.1 p.2) (ex_len p.1 p.2)
  have hset : ({ω | P ω.1} : Set exTree.Branch) =
      ((Finset.univ.filter fun p : Bool × Bool => P (b p).1).map
        ⟨b, fun p q h => by
          have : [p.1, false, p.2] = [q.1, false, q.2] := congrArg (fun x : exTree.Branch => x.1) h
          simp only [List.cons.injEq, and_true, true_and] at this
          exact Prod.ext this.1 this.2⟩ : Finset exTree.Branch) := by
    ext ω
    obtain ⟨i, j, h⟩ := ex_branch ω
    constructor
    · intro hP
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
      exact ⟨(i, j), ⟨Finset.mem_univ _, by
        show P [i, false, j]
        rw [← h]; exact hP⟩, Subtype.ext h.symm⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
      rintro ⟨p, hp, rfl⟩
      exact hp.2
  have hb : ∀ p, (exKernel.law {b p}).toReal = 1 / 2 * (if p.1 = p.2 then 1 / 4 else 3 / 4) := by
    intro p
    rw [exKernel.law_singleton]
    show (ENNReal.ofReal (exKernel.w [p.1, false, p.2])).toReal = _
    rw [ex_w3, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  rw [hset, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    Finset.sum_map]
  refine (Finset.sum_congr rfl fun p _ => hb p).trans ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  show (((if P [true, false, true] then _ else _) + (if P [true, false, false] then _ else _)) +
    ((if P [false, false, true] then _ else _) + (if P [false, false, false] then _ else _)) :
      ℝ) = _
  norm_num
  ring

theorem cond_toReal {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {s t : Set Ω}
    (hs : MeasurableSet s) :
    (μ[|s] t).toReal = (μ (s ∩ t)).toReal / (μ s).toReal := by
  rw [cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

theorem proof_3_4 : claim_3_4 := by
  refine ⟨fun S T K => ⟨T.markov _ _, fun h hh hl hw e he => K.step hh hl hw he⟩,
    exTree, exKernel, exCoarse, ?_, ?_⟩
  · intro H
    have hA : MeasurableSet[⨆ k ≤ 2, MeasurableSpace.comap
        (fun ω => exCoarse (exTree.H k ω)) ⊤] {ω | exCoarse (exTree.H 1 ω) = 1} := by
      have h1 : MeasurableSpace.comap (fun ω => exCoarse (exTree.H 1 ω)) ⊤ ≤
          ⨆ k ≤ 2, MeasurableSpace.comap (fun ω => exCoarse (exTree.H k ω)) ⊤ :=
        le_iSup₂_of_le 1 (by norm_num) le_rfl
      exact h1 _ ⟨{1}, trivial, rfl⟩
    have e1 : (exKernel.law {ω | exCoarse (ω.1.take 1) = 1 ∧ exCoarse (ω.1.take 2) = 3}).toReal =
        1 / 2 := by
      rw [ex_law fun l => exCoarse (l.take 1) = 1 ∧ exCoarse (l.take 2) = 3]
      norm_num [exCoarse]
    have e2 : (exKernel.law {ω | (exCoarse (ω.1.take 1) = 1 ∧ exCoarse (ω.1.take 2) = 3) ∧
        exCoarse (ω.1.take 3) = 4}).toReal = 1 / 8 := by
      rw [ex_law fun l => (exCoarse (l.take 1) = 1 ∧ exCoarse (l.take 2) = 3) ∧
        exCoarse (l.take 3) = 4]
      norm_num [exCoarse]
    have e3 : (exKernel.law {ω | exCoarse (ω.1.take 2) = 3}).toReal = 1 := by
      rw [ex_law fun l => exCoarse (l.take 2) = 3]
      norm_num [exCoarse]
    have e4 : (exKernel.law {ω | exCoarse (ω.1.take 2) = 3 ∧ exCoarse (ω.1.take 3) = 4}).toReal =
        1 / 2 := by
      rw [ex_law fun l => exCoarse (l.take 2) = 3 ∧ exCoarse (l.take 3) = 4]
      norm_num [exCoarse]
    have key := H 2 (by simp [exTree]) _ hA 3 4 ?_
    · have := congrArg ENNReal.toReal key
      rw [cond_toReal _ MeasurableSet.of_discrete, cond_toReal _ MeasurableSet.of_discrete] at this
      have h2 : (1 / 8 : ℝ) / (1 / 2) = (1 / 2) / 1 :=
        (congrArg₂ (· / ·) e2 e1).symm.trans (this.trans (congrArg₂ (· / ·) e4 e3))
      norm_num at h2
    · intro h0
      have h1 := (congrArg ENNReal.toReal h0).symm.trans e1
      norm_num at h1
  · refine ⟨[true, false], [false, false], ex_node2 _, ex_node2 _, by simp, rfl, by simp [exTree],
      rfl, by rw [ex_w2]; norm_num, by rw [ex_w2]; norm_num, 4, fun h => ?_⟩
    have := congrArg ENNReal.toReal h
    rw [cond_toReal _ MeasurableSet.of_discrete, cond_toReal _ MeasurableSet.of_discrete] at this
    have e1 : ∀ i, (exKernel.law {ω | ω.1.take 2 = [i, false]}).toReal = 1 / 2 := by
      intro i
      rw [ex_law fun l => l.take 2 = [i, false]]
      cases i <;> norm_num
    have e2 : (exKernel.law {ω | ω.1.take 2 = [true, false] ∧
        exCoarse (ω.1.take 3) = 4}).toReal = 1 / 8 := by
      rw [ex_law fun l => l.take 2 = [true, false] ∧ exCoarse (l.take 3) = 4]
      norm_num [exCoarse]
    have e3 : (exKernel.law {ω | ω.1.take 2 = [false, false] ∧
        exCoarse (ω.1.take 3) = 4}).toReal = 3 / 8 := by
      rw [ex_law fun l => l.take 2 = [false, false] ∧ exCoarse (l.take 3) = 4]
      norm_num [exCoarse]
    have h2 : (1 / 8 : ℝ) / (1 / 2) = (3 / 8) / (1 / 2) :=
      (congrArg₂ (· / ·) e2 (e1 true)).symm.trans (this.trans (congrArg₂ (· / ·) e3 (e1 false)))
    norm_num at h2

end Nightfall.Realization
