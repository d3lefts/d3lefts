import GEOriginalReadSets

/-! Section 10.2: count actual successful secrets, partitioned by the
realized transcript. The decoder is a function of that transcript
only. A fixed maximizing set and a reachable decoder attain the bound. -/
namespace Nightfall.PaperVIIAffinePosterior
open Finset
section
variable {X Y Z : Type*} [Finite X]

abbrev TraceImage (c : X → Y) := Set.range c

noncomputable def traceRepresentative (c : X → Y) (y : TraceImage c) : X :=
  Classical.choose y.2

theorem trace_representative_spec (c : X → Y) (y : TraceImage c) :
    c (traceRepresentative c y) = y.1 := Classical.choose_spec y.2

noncomputable instance traceImageFinite (c : X → Y) : Finite (TraceImage c) :=
  Finite.of_surjective (fun x => (⟨c x,⟨x,rfl⟩⟩ : TraceImage c)) (by
    rintro ⟨y,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩)

abbrev TraceFiber (c : X → Y) (y : TraceImage c) := {x : X // c x = y.1}
abbrev GuessFiber (c : X → Y) (T : X → Z) (g : Y → Z) (y : TraceImage c) :=
  {x : X // c x = y.1 ∧ T x = g y.1}

noncomputable def tracePartition (c : X → Y) :
    X ≃ (Σ y : TraceImage c, TraceFiber c y) where
  toFun x := ⟨⟨c x,⟨x,rfl⟩⟩,⟨x,rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    subst y
    rfl

noncomputable def guessPartition (c : X → Y) (T : X → Z) (g : Y → Z) :
    {x : X // T x = g (c x)} ≃ (Σ y : TraceImage c, GuessFiber c T g y) where
  toFun x := ⟨⟨c x.1,⟨x.1,rfl⟩⟩,⟨x.1,rfl,x.2⟩⟩
  invFun p := ⟨p.2.1,by rw [p.2.2.1]; exact p.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y,hy⟩,⟨x,hx,hg⟩⟩
    subst y
    rfl

theorem trace_partition_card (c : X → Y) :
    Nat.card X = ∑ y : TraceImage c, Nat.card (TraceFiber c y) := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  letI : Fintype (TraceImage c) := Fintype.ofFinite _
  letI (y : TraceImage c) : Fintype (TraceFiber c y) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (tracePartition c)).trans Fintype.card_sigma

theorem guess_partition_card (c : X → Y) (T : X → Z) (g : Y → Z) :
    Nat.card {x : X // T x = g (c x)} =
      ∑ y : TraceImage c, Nat.card (GuessFiber c T g y) := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  letI : Fintype (TraceImage c) := Fintype.ofFinite _
  letI (y : TraceImage c) : Fintype (GuessFiber c T g y) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (guessPartition c T g)).trans Fintype.card_sigma

noncomputable def actualRecovery (c : X → Y) (T : X → Z) (g : Y → Z) : ℝ :=
  (Nat.card {x : X // T x = g (c x)} : ℝ) / Nat.card X

theorem recovery_bound_from_fibers [Nonempty X]
    (c : X → Y) (T : X → Z) (g : Y → Z) (B : ℝ)
    (h : ∀ y : TraceImage c, (Nat.card (GuessFiber c T g y) : ℝ) ≤
      B * Nat.card (TraceFiber c y)) :
    actualRecovery c T g ≤ B := by
  classical
  letI : Fintype (TraceImage c) := Fintype.ofFinite _
  have hp : 0 < (Nat.card X : ℝ) := by exact_mod_cast (Nat.card_pos (α := X))
  apply (div_le_iff₀ hp).2
  change (Nat.card {x : X // T x = g (c x)} : ℝ) ≤ B * Nat.card X
  rw [guess_partition_card c T g,trace_partition_card c, Nat.cast_sum,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => h y

theorem recovery_eq_from_fibers [Nonempty X]
    (c : X → Y) (T : X → Z) (g : Y → Z) (B : ℝ)
    (h : ∀ y : TraceImage c, (Nat.card (GuessFiber c T g y) : ℝ) =
      B * Nat.card (TraceFiber c y)) :
    actualRecovery c T g = B := by
  classical
  letI : Fintype (TraceImage c) := Fintype.ofFinite _
  have hp : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := X)))
  apply (div_eq_iff hp).2
  change (Nat.card {x : X // T x = g (c x)} : ℝ) = B * Nat.card X
  rw [guess_partition_card c T g,trace_partition_card c, Nat.cast_sum,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => h y

end
section
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [DecidableEq V]
  [Finite (Secret (ZMod 2) V)]

/-- For any decoder, a reachable guess has the exact posterior mass,
and an unreachable guess has zero mass. -/
theorem binary_task_guess_bound
    (t : Tree (ZMod 2) V) (s : Secret (ZMod 2) V) (W : Submodule (ZMod 2) V)
    [Finite (Secret (ZMod 2) W)] (y : Secret (ZMod 2) W) :
    (Nat.card (TaskFiber t s W.dualRestrict y) : ℝ) / Nat.card (TaskLeaf t s) ≤
      1 / (2 : ℝ) ^ (Module.finrank (ZMod 2) W -
        Module.finrank (ZMod 2) (W ⊓ pathSpan t s : Submodule (ZMod 2) V)) := by
  classical
  by_cases hy : y-W.dualRestrict s ∈ TaskImage t s W.dualRestrict
  · exact le_of_eq (binary_task_posterior_probability t s W y hy)
  · letI : IsEmpty (TaskFiber t s W.dualRestrict y) :=
      ⟨fun r => hy ((task_image_iff t s W.dualRestrict y).mp ⟨r.1,r.2.1,r.2.2⟩)⟩
    simp
    positivity

noncomputable def reachableDecoder (t : Tree (ZMod 2) V) (W : Submodule (ZMod 2) V) :
    List (V × ZMod 2) → Secret (ZMod 2) W := by
  classical
  exact fun y => if h : y ∈ Set.range (trace t) then
    W.dualRestrict (traceRepresentative (trace t) ⟨y,h⟩) else 0

theorem reachable_decoder_spec (t : Tree (ZMod 2) V) (W : Submodule (ZMod 2) V)
    (y : TraceImage (trace t)) :
    reachableDecoder t W y.1 = W.dualRestrict (traceRepresentative (trace t) y) := by
  classical
  unfold reachableDecoder
  rw [dif_pos y.2]

theorem adaptive_recovery_bound (W : Submodule (ZMod 2) V)
    [Finite (Secret (ZMod 2) W)] (R : Finset V) (q : ℕ)
    (t : Tree (ZMod 2) V) (ht : ReadSetBudget R q t)
    (g : List (V × ZMod 2) → Secret (ZMod 2) W) :
    actualRecovery (trace t) W.dualRestrict g ≤
      1 / (2 : ℝ) ^ (Module.finrank (ZMod 2) W - bestIntersectionRank W R q) := by
  classical
  apply recovery_bound_from_fibers
  intro y
  let s := traceRepresentative (trace t) y
  have hs : trace t s = y.1 := trace_representative_spec (trace t) y
  have h := binary_task_guess_bound t s W (g y.1)
  have he := adaptive_intersection_bound W R q t ht s
  have hpow : (2 : ℝ) ^ (Module.finrank (ZMod 2) W - bestIntersectionRank W R q) ≤
      (2 : ℝ) ^ (Module.finrank (ZMod 2) W -
        Module.finrank (ZMod 2) (W ⊓ pathSpan t s : Submodule (ZMod 2) V)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left he _)
  have hpos : 0 < (2 : ℝ) ^ (Module.finrank (ZMod 2) W - bestIntersectionRank W R q) := by positivity
  have hle := h.trans (one_div_le_one_div_of_le hpos hpow)
  have hmass : 0 < (Nat.card (TaskLeaf t s) : ℝ) := by
    letI : Nonempty (TaskLeaf t s) := ⟨⟨s,rfl⟩⟩
    exact_mod_cast (Nat.card_pos (α := TaskLeaf t s))
  have hmul := (div_le_iff₀ hmass).mp hle
  simpa only [TaskFiber,TaskLeaf,GuessFiber,TraceFiber,hs] using hmul

theorem fixed_recovery_attains (W : Submodule (ZMod 2) V)
    [Finite (Secret (ZMod 2) W)] (R : Finset V) (q : ℕ) :
    ∃ J : Finset V, J ⊆ R ∧ J.card ≤ q ∧
      ReadSetBudget R q (fixedReadTree J.toList : Tree (ZMod 2) V) ∧
      actualRecovery (trace (fixedReadTree J.toList)) W.dualRestrict
        (reachableDecoder (fixedReadTree J.toList) W) =
          1 / (2 : ℝ) ^ (Module.finrank (ZMod 2) W - bestIntersectionRank W R q) := by
  classical
  obtain ⟨J,hJ,hc,ht,hr⟩ := fixed_intersection_attains (K := ZMod 2) W R q
  refine ⟨J,hJ,hc,ht,?_⟩
  let t : Tree (ZMod 2) V := fixedReadTree J.toList
  change actualRecovery (trace t) W.dualRestrict (reachableDecoder t W) = _
  apply recovery_eq_from_fibers
  intro y
  let s := traceRepresentative (trace t) y
  have hs : trace t s = y.1 := trace_representative_spec (trace t) y
  have hg : reachableDecoder t W y.1 = W.dualRestrict s := reachable_decoder_spec t W y
  have hy : W.dualRestrict s-W.dualRestrict s ∈ TaskImage t s W.dualRestrict := by simp
  have h := binary_task_posterior_probability t s W (W.dualRestrict s) hy
  have he : Module.finrank (ZMod 2) (W ⊓ pathSpan t s : Submodule (ZMod 2) V) =
      bestIntersectionRank W R q := hr s
  rw [he] at h
  have hmass : (Nat.card (TaskLeaf t s) : ℝ) ≠ 0 := by
    letI : Nonempty (TaskLeaf t s) := ⟨⟨s,rfl⟩⟩
    exact_mod_cast (Nat.ne_of_gt (Nat.card_pos (α := TaskLeaf t s)))
  have hmul := (div_eq_iff hmass).mp h
  simpa only [TaskFiber,TaskLeaf,GuessFiber,TraceFiber,hs,hg] using hmul

end
end Nightfall.PaperVIIAffinePosterior
