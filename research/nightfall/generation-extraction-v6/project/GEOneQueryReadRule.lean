import GEQuotientPayment

/-! Section 4.2 (`thm:onequery`), read rule. Labels live in a finite `F₂`-space `V`;
`w` is the query distribution `π` extended by zero. After reading a set `S` of original
supported labels the branches are grouped modulo `L = span S` and `π` is pushed forward
to `V ⧸ L`. The rule: while some nonzero quotient difference has harmonic overlap
`> 4η`, pick supported labels `a, b` whose sum lies in that class and read those of
`a, b` not already in `L`. The rule depends only on `π`. We prove both caps of the
theorem for this same rule (`#reads ≤ rank`, `#reads ≤ H₂(π)/(2η)`), the stopping
condition `λ*(π̄) ≤ 4η`, and the resulting variance bound `≤ η` for every compressed
effect on `V ⧸ L` (the conditional form of Lemma 4.1). Natural logarithms throughout;
`entropy w / log 2 = H₂(π)`. -/

namespace Nightfall.GEv6.OneQuery
open Finset Real Nightfall.GEv6

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Finite quotient type, classical. -/
noncomputable def quotFintype (L : Submodule (ZMod 2) V) : Fintype (V ⧸ L) :=
  Fintype.ofFinite _

attribute [local instance] quotFintype

open Classical

/-- Pushforward `π̄` of the query weights to `V ⧸ L`. -/
noncomputable def push (L : Submodule (ZMod 2) V) (w : V → ℝ) : V ⧸ L → ℝ :=
  sliceMass (fun x : V => (Submodule.Quotient.mk x : V ⧸ L)) w

theorem push_nonneg (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (y : V ⧸ L) : 0 ≤ push L w y :=
  slice_nonneg _ w hw y

theorem push_total (L : Submodule (ZMod 2) V) (w : V → ℝ) :
    ∑ y, push L w y = ∑ x, w x := by
  unfold push sliceMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Pushing forward in two steps equals pushing forward once. -/
theorem push_factor {L M : Submodule (ZMod 2) V} (h : L ≤ M) (w : V → ℝ) :
    sliceMass (Submodule.factor h) (push L w) = push M w := by
  unfold push
  rw [slice_compose]
  have e : ((Submodule.factor h) ∘ fun x : V => (Submodule.Quotient.mk x : V ⧸ L)) =
      fun x : V => (Submodule.Quotient.mk x : V ⧸ M) := by
    funext x
    exact Submodule.factor_mk h x
  rw [e]

theorem factor_mk' {L M : Submodule (ZMod 2) V} (h : L ≤ M) (x : V) :
    Submodule.factor h (Submodule.Quotient.mk x : V ⧸ L) = (Submodule.Quotient.mk x : V ⧸ M) :=
  Submodule.factor_mk h x

theorem module_finite : Module.Finite (ZMod 2) V :=
  ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩

/-- A larger read span is a further coarsening: entropy cannot increase. -/
theorem push_entropy_mono {L M : Submodule (ZMod 2) V} (h : L ≤ M) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) : entropy (push M w) ≤ entropy (push L w) := by
  rw [← push_factor h w]
  exact deterministic_entropy_drop _ _ (push_nonneg L w hw)

theorem mk_eq_iff_sup_span (L : Submodule (ZMod 2) V) (v x y : V) :
    (Submodule.Quotient.mk y : V ⧸ (L ⊔ Submodule.span (ZMod 2) ({v} : Set V))) =
        Submodule.Quotient.mk x ↔
      (Submodule.Quotient.mk y : V ⧸ L) = Submodule.Quotient.mk x ∨
        (Submodule.Quotient.mk y : V ⧸ L) =
          Submodule.Quotient.mk x + Submodule.Quotient.mk v := by
  rw [← Submodule.Quotient.mk_add]
  simp only [Submodule.Quotient.eq]
  constructor
  · intro h
    obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp h
    rcases (binary_span_one v t).mp ht with h0 | h1
    · left
      rw [← hut, h0, add_zero]
      exact hu
    · right
      have e : y - (x + v) = u := by
        rw [← sub_sub, ← hut, h1]
        abel
      rw [e]
      exact hu
  · rintro (h | h)
    · exact Submodule.mem_sup_left h
    · have e : y - x = (y - (x + v)) + v := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v)))

/-- **One merge round.** Quotienting by `⟨v⟩` (with `v ∉ L`) lowers the entropy of the
pushed-forward law by at least `log 2 · λ_{π̄}(v̄)` nats. -/
theorem step_payment (L : Submodule (ZMod 2) V) (v : V) (hv : v ∉ L)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    Real.log 2 * overlap (push L w) translateEquiv (Submodule.Quotient.mk v : V ⧸ L) ≤
      entropy (push L w) -
        entropy (push (L ⊔ Submodule.span (ZMod 2) ({v} : Set V)) w) := by
  have hLM : L ≤ L ⊔ Submodule.span (ZMod 2) ({v} : Set V) := le_sup_left
  have hu0 : (Submodule.Quotient.mk v : V ⧸ L) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hv
  let T : (V ⧸ L) ≃ (V ⧸ L) := Equiv.addRight (Submodule.Quotient.mk v)
  have hfix : ∀ x, T x ≠ x := by
    intro x h
    apply hu0
    have h' : x + (Submodule.Quotient.mk v : V ⧸ L) = x + 0 := by
      rw [add_zero]
      exact h
    exact add_left_cancel h'
  have hf : ∀ x y : V ⧸ L,
      Submodule.factor hLM y = Submodule.factor hLM x ↔ y = x ∨ y = T x := by
    intro x y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective L x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective L y
    rw [factor_mk' hLM, factor_mk' hLM]
    exact mk_eq_iff_sup_span L v a b
  have h := actual_pair_quotient_entropy_payment (Submodule.factor hLM) T hfix hf
    (push L w) (push_nonneg L w hw)
  rw [push_factor hLM w] at h
  have hov : overlap (push L w) translateEquiv (Submodule.Quotient.mk v : V ⧸ L) =
      ∑ x, harmonic (push L w x) (push L w (T x)) := rfl
  rw [hov]
  exact h

theorem push_pos_witness (L : Submodule (ZMod 2) V) (w : V → ℝ) (x : V ⧸ L)
    (h : 0 < push L w x) :
    ∃ a : V, (Submodule.Quotient.mk a : V ⧸ L) = x ∧ 0 < w a := by
  unfold push sliceMass at h
  have h' : ∑ _y : V, (0 : ℝ) <
      ∑ y : V, (if (Submodule.Quotient.mk y : V ⧸ L) = x then w y else 0) := by
    rw [Finset.sum_const_zero]
    exact h
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt h'
  by_cases hax : (Submodule.Quotient.mk a : V ⧸ L) = x
  · rw [if_pos hax] at ha
    exact ⟨a, hax, ha⟩
  · rw [if_neg hax] at ha
    exact absurd ha (lt_irrefl 0)

theorem harmonic_pos_left {p q : ℝ} (hp : 0 ≤ p) (h : 0 < harmonic p q) : 0 < p := by
  rcases hp.lt_or_eq with hp' | hp'
  · exact hp'
  · rw [← hp'] at h
    simp [harmonic] at h

theorem harmonic_pos_right {p q : ℝ} (hq : 0 ≤ q) (h : 0 < harmonic p q) : 0 < q := by
  rcases hq.lt_or_eq with hq' | hq'
  · exact hq'
  · rw [← hq'] at h
    simp [harmonic] at h

/-- A quotient difference with positive harmonic overlap is the class of a sum of two
supported original labels. -/
theorem overlap_pos_witness (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (d : V ⧸ L) (h : 0 < overlap (push L w) translateEquiv d) :
    ∃ a b : V, 0 < w a ∧ 0 < w b ∧ (Submodule.Quotient.mk (a + b) : V ⧸ L) = d := by
  have h' : ∑ _x : V ⧸ L, (0 : ℝ) <
      ∑ x, harmonic (push L w x) (push L w (x + d)) := by
    rw [Finset.sum_const_zero]
    exact h
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt h'
  obtain ⟨a, hax, ha⟩ := push_pos_witness L w x
    (harmonic_pos_left (push_nonneg L w hw x) hx)
  obtain ⟨b, hbx, hb⟩ := push_pos_witness L w (x + d)
    (harmonic_pos_right (push_nonneg L w hw (x + d)) hx)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [Submodule.Quotient.mk_add, hax, hbx, ← add_assoc, binary_add_self_zero, zero_add]

/-- Invariant of the read rule after reading `S`: only supported labels are read, they
are independent (`|S| ≤ dim span S`), and every read was paid for by entropy. -/
structure ReadInv (w : V → ℝ) (η : ℝ) (S : Finset V) : Prop where
  supp : ∀ a ∈ S, 0 < w a
  rank : S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set V))
  budget : 2 * η * Real.log 2 * S.card ≤
    entropy w - entropy (push (Submodule.span (ZMod 2) (S : Set V)) w)

/-- Pushing forward never increases entropy. -/
theorem push_entropy_le (L : Submodule (ZMod 2) V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    entropy (push L w) ≤ entropy w :=
  deterministic_entropy_drop _ w hw

theorem readInv_empty (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (η : ℝ) : ReadInv w η ∅ where
  supp := by simp
  rank := by simp
  budget := by
    have h := push_entropy_le (Submodule.span (ZMod 2) ((∅ : Finset V) : Set V)) w hw
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith

/-- Adding one original label outside the current span. -/
theorem insert_step (w : V → ℝ) {S : Finset V} {x : V}
    (hsupp : ∀ a ∈ S, 0 < w a)
    (hrank : S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set V)))
    (hx : x ∉ Submodule.span (ZMod 2) (S : Set V)) (hwx : 0 < w x) :
    (∀ a ∈ insert x S, 0 < w a) ∧
    (insert x S).card ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V)) ∧
    Submodule.span (ZMod 2) (S : Set V) ≤
      Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V) ∧
    S.card < (insert x S).card ∧ (insert x S).card ≤ S.card + 1 ∧
    x ∈ Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V) := by
  haveI : Module.Finite (ZMod 2) V := module_finite
  have hxS : x ∉ S := fun h => hx (Submodule.subset_span (Finset.mem_coe.mpr h))
  have hle : Submodule.span (ZMod 2) (S : Set V) ≤
      Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V) :=
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert x S))
  have hmem : x ∈ Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self x S))
  have hlt : Submodule.span (ZMod 2) (S : Set V) <
      Submodule.span (ZMod 2) ((insert x S : Finset V) : Set V) := by
    refine lt_of_le_of_ne hle ?_
    intro h
    apply hx
    rw [h]
    exact hmem
  have hfr := Submodule.finrank_lt_finrank_of_lt hlt
  have hc1 := Finset.card_insert_le x S
  have hc2 : S.card < (insert x S).card := Finset.card_lt_card (Finset.ssubset_insert hxS)
  refine ⟨?_, by omega, hle, hc2, hc1, hmem⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact hwx
  · exact hsupp a h

/-- Budget bookkeeping: a round that adds at most two labels and whose span contains
`L ⊔ ⟨v⟩` with `λ(v̄) > 4η` keeps the entropy invariant. -/
theorem budget_step (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (η : ℝ) (hη : 0 < η)
    {S S' : Finset V} {v : V}
    (hS : 2 * η * Real.log 2 * S.card ≤
      entropy w - entropy (push (Submodule.span (ZMod 2) (S : Set V)) w))
    (hv : v ∉ Submodule.span (ZMod 2) (S : Set V))
    (hbig : 4 * η < overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv
      (Submodule.Quotient.mk v))
    (hspan : Submodule.span (ZMod 2) (S : Set V) ⊔ Submodule.span (ZMod 2) ({v} : Set V) ≤
      Submodule.span (ZMod 2) (S' : Set V))
    (hcard : S'.card ≤ S.card + 2) :
    2 * η * Real.log 2 * S'.card ≤
      entropy w - entropy (push (Submodule.span (ZMod 2) (S' : Set V)) w) := by
  have hpay := step_payment (Submodule.span (ZMod 2) (S : Set V)) v hv w hw
  have hmono := push_entropy_mono hspan w hw
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 2 * (4 * η) ≤ Real.log 2 *
      overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv
        (Submodule.Quotient.mk v) :=
    mul_le_mul_of_nonneg_left hbig.le hl.le
  have hc : (S'.card : ℝ) ≤ S.card + 2 := by exact_mod_cast hcard
  have h2 : 2 * η * Real.log 2 * S'.card ≤ 2 * η * Real.log 2 * (S.card + 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  nlinarith

/-- **One round of the read rule.** If some nonzero quotient difference has harmonic
overlap `> 4η`, reading the needed original labels keeps the invariant and strictly
increases the number of reads. -/
theorem extend (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (η : ℝ) (hη : 0 < η) (S : Finset V)
    (hS : ReadInv w η S) (d : V ⧸ Submodule.span (ZMod 2) (S : Set V)) (hd : d ≠ 0)
    (hbig : 4 * η < overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d) :
    ∃ S' : Finset V, ReadInv w η S' ∧ S.card < S'.card := by
  have h4 : (0 : ℝ) < 4 * η := by linarith
  obtain ⟨a, b, ha, hb, hab⟩ :=
    overlap_pos_witness (Submodule.span (ZMod 2) (S : Set V)) w hw d (lt_trans h4 hbig)
  have hv : a + b ∉ Submodule.span (ZMod 2) (S : Set V) := by
    intro h
    apply hd
    rw [← hab, Submodule.Quotient.mk_eq_zero]
    exact h
  rw [← hab] at hbig
  -- the span of any admissible new read set contains `Submodule.span (ZMod 2) (S : Set V) ⊔ ⟨a+b⟩`
  have hsup : ∀ M : Submodule (ZMod 2) V, Submodule.span (ZMod 2) (S : Set V) ≤ M → a ∈ M → b ∈ M →
      Submodule.span (ZMod 2) (S : Set V) ⊔ Submodule.span (ZMod 2) ({a + b} : Set V) ≤ M := by
    intro M hLM haM hbM
    refine sup_le hLM ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact M.add_mem haM hbM
  by_cases haL : a ∈ Submodule.span (ZMod 2) (S : Set V)
  · -- only `b` is new
    have hbL : b ∉ Submodule.span (ZMod 2) (S : Set V) := by
      intro hbL
      exact hv (Submodule.add_mem _ haL hbL)
    obtain ⟨hs1, hr1, hle1, hc1, hc1', hm1⟩ := insert_step w hS.supp hS.rank hbL hb
    refine ⟨insert b S, ⟨hs1, hr1, ?_⟩, hc1⟩
    exact budget_step w hw η hη hS.budget hv hbig
      (hsup _ hle1 (hle1 haL) hm1) (by omega)
  · by_cases hbL : b ∈ Submodule.span (ZMod 2) (S : Set V)
    · obtain ⟨hs1, hr1, hle1, hc1, hc1', hm1⟩ := insert_step w hS.supp hS.rank haL ha
      refine ⟨insert a S, ⟨hs1, hr1, ?_⟩, hc1⟩
      exact budget_step w hw η hη hS.budget hv hbig
        (hsup _ hle1 hm1 (hle1 hbL)) (by omega)
    · -- both new: read `b`, then `a`, which is still outside the span
      obtain ⟨hs1, hr1, hle1, hc1, hc1', hm1⟩ := insert_step w hS.supp hS.rank hbL hb
      have haL' : a ∉ Submodule.span (ZMod 2) ((insert b S : Finset V) : Set V) := by
        intro h
        rw [Finset.coe_insert, Submodule.mem_span_insert] at h
        obtain ⟨c, z, hz, hcz⟩ := h
        have hc : c = 0 ∨ c = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c
        rcases hc with rfl | rfl
        · apply haL
          rw [hcz, zero_smul, zero_add]
          exact hz
        · apply hv
          rw [hcz, one_smul]
          have e : b + z + b = z := by
            rw [add_comm b z, add_assoc, binary_add_self_zero, add_zero]
          rw [e]
          exact hz
      obtain ⟨hs2, hr2, hle2, hc2, hc2', hm2⟩ := insert_step w hs1 hr1 haL' ha
      refine ⟨insert a (insert b S), ⟨hs2, hr2, ?_⟩, lt_trans hc1 hc2⟩
      exact budget_step w hw η hη hS.budget hv hbig
        (hsup _ (le_trans hle1 hle2) hm2 (hle2 hm1)) (by omega)

/-- **The read rule terminates** with the stopping condition `λ*(π̄) ≤ 4η`. -/
theorem read_rule_exists (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset V, ReadInv w η S ∧
      ∀ d : V ⧸ Submodule.span (ZMod 2) (S : Set V), d ≠ 0 →
        overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d ≤ 4 * η := by
  suffices H : ∀ n : ℕ, ∀ S : Finset V, Fintype.card V - S.card ≤ n → ReadInv w η S →
      ∃ S : Finset V, ReadInv w η S ∧
        ∀ d : V ⧸ Submodule.span (ZMod 2) (S : Set V), d ≠ 0 →
          overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d ≤ 4 * η from
    H _ ∅ le_rfl (readInv_empty w hw η)
  intro n
  induction n with
  | zero =>
    intro S hn hS
    by_cases hdone : ∀ d : V ⧸ Submodule.span (ZMod 2) (S : Set V), d ≠ 0 →
        overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d ≤ 4 * η
    · exact ⟨S, hS, hdone⟩
    · push_neg at hdone
      obtain ⟨d, hd, hbig⟩ := hdone
      obtain ⟨S', -, hlt⟩ := extend w hw η hη S hS d hd hbig
      have h1 := Finset.card_le_univ S'
      omega
  | succ n ih =>
    intro S hn hS
    by_cases hdone : ∀ d : V ⧸ Submodule.span (ZMod 2) (S : Set V), d ≠ 0 →
        overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d ≤ 4 * η
    · exact ⟨S, hS, hdone⟩
    · push_neg at hdone
      obtain ⟨d, hd, hbig⟩ := hdone
      obtain ⟨S', hS', hlt⟩ := extend w hw η hη S hS d hd hbig
      exact ih S' (by omega) hS'

/-- **Theorem 4.2, read rule and caps.** For a query distribution `π` (`w`) and `η > 0`
there is one deterministic, nonadaptive set `S` of original supported labels such that
`|S| ≤ rank(supp π)` and `|S| ≤ H₂(π)/(2η)` (stated in nats as
`|S| ≤ H(π)/(2η ln 2)`), and every nonzero difference of the pushed-forward law on
`V ⧸ span S` has harmonic overlap at most `4η`. -/
theorem one_query_read_rule (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset V, (∀ a ∈ S, 0 < w a) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a : V | 0 < w a}) ∧
      (S.card : ℝ) ≤ entropy w / (2 * η * Real.log 2) ∧
      ∀ d : V ⧸ Submodule.span (ZMod 2) (S : Set V), d ≠ 0 →
        overlap (push (Submodule.span (ZMod 2) (S : Set V)) w) translateEquiv d ≤ 4 * η := by
  haveI : Module.Finite (ZMod 2) V := module_finite
  obtain ⟨S, hS, hstop⟩ := read_rule_exists w hw η hη
  refine ⟨S, hS.supp, ?_, ?_, hstop⟩
  · refine le_trans hS.rank (Submodule.finrank_mono (Submodule.span_mono ?_))
    intro a ha
    exact hS.supp a (Finset.mem_coe.mp ha)
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hH : 0 ≤ entropy (push (Submodule.span (ZMod 2) (S : Set V)) w) :=
      entropy_law_nonnegative _ (push_nonneg _ w hw) (by rw [push_total, hw1])
    rw [le_div_iff₀ (by positivity)]
    have := hS.budget
    nlinarith

/-- The rank cap in terms of a label set `R`, when `π` is supported on `R ∪ {0}`. -/
theorem rank_cap_labels (w : V → ℝ) (R : Set V)
    (hR : ∀ a, 0 < w a → a ∈ insert (0 : V) R) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a : V | 0 < w a}) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) R) := by
  haveI : Module.Finite (ZMod 2) V := module_finite
  apply Submodule.finrank_mono
  exact (Submodule.span_mono (fun a ha => hR a ha)).trans (le_of_eq Submodule.span_insert_zero)

/-- **Every-transcript variance.** At the stop, for every compressed centered effect
`K̄` on `V ⧸ span S` (Hermitian entry norms, rows of energy `≤ 1/4`, as produced by the
conditional form of Lemma 4.1 from `0 ≤ K̄ ≤ I`), the variance of the acceptance over
the uniform residual secret is at most `η`. -/
theorem read_rule_variance (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (η : ℝ) (hη : 0 < η) (L : Submodule (ZMod 2) V)
    (hstop : ∀ d : V ⧸ L, d ≠ 0 → overlap (push L w) translateEquiv d ≤ 4 * η)
    (K : V ⧸ L → V ⧸ L → ℂ) (hsym : ∀ a b, ‖K a b‖ = ‖K b a‖)
    (hrow : ∀ a, (∑ b, ‖K a b‖ ^ 2) ≤ 1 / 4) :
    (∑ s : AddChar (V ⧸ L) ℂ,
      (centeredAcceptance (push L w) K s -
        ((∑ s' : AddChar (V ⧸ L) ℂ, centeredAcceptance (push L w) K s') /
          (Fintype.card (V ⧸ L) : ℝ))) ^ 2) /
        (Fintype.card (V ⧸ L) : ℝ) ≤ η := by
  have h := one_query_variance_bound (fun x => binary_add_self_zero x) (push L w) K
    (push_nonneg L w hw) (by rw [push_total, hw1]) hsym hrow (4 * η) (by linarith) hstop
  calc _ ≤ 4 * η / 4 := h
    _ = η := by ring

end Nightfall.GEv6.OneQuery
