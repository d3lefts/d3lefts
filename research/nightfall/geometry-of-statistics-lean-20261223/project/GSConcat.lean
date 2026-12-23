import GSConcatStatements
import GSReached
import GSDuality
import DSTensor
import Main

/-! Coset concatenation: weights, generators and the dual (Proposition 15.1). -/

namespace Nightfall.GeometryOfStatistics

open Nightfall.GBC Nightfall.DistanceSaturation Nightfall.SpanWeight

section Basics
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem w2_self (x : Word ι) : x + x = 0 := by
  funext i
  exact z2_add_self _

theorem w2_cancel (x g : Word ι) : g + (x + g) = x := by
  rw [add_comm x g, ← add_assoc, w2_self, zero_add]

theorem low_eq {C : Code ι} {k : ℕ} (h : spanWeight C ≤ k) : low C k = C := by
  refine le_antisymm (low_le C k) ?_
  conv_lhs => rw [← low_spanWeight C]
  exact Submodule.span_mono fun c hc => ⟨hc.1, hc.2.trans h⟩

theorem spanWeight_le {C : Code ι} {k : ℕ} (h : C ≤ low C k) : spanWeight C ≤ k :=
  Nat.sInf_le (le_antisymm (low_le C k) h)

theorem spanWeight_bot : spanWeight (⊥ : Code ι) = 0 :=
  Nat.le_zero.mp (spanWeight_le bot_le)

theorem wt_unit_le (i : ι) : wt (unitWord i : Word ι) ≤ 1 :=
  (wt_le_card {i} fun k hk => unitWord_ne fun e => hk (e ▸ Finset.mem_singleton_self _)).trans
    (le_of_eq (Finset.card_singleton i))

end Basics

section CosetDist
variable {β : Type*} [Fintype β] [DecidableEq β]

theorem cosetDist_spec (R : Code β) (g : Word β) : ∃ r ∈ R, wt (g + r) = cosetDist R g :=
  Nat.sInf_mem (s := {w | ∃ r ∈ R, wt (g + r) = w}) ⟨_, 0, R.zero_mem, rfl⟩

theorem cosetDist_le {R : Code β} {g x : Word β} (h : x + g ∈ R) : cosetDist R g ≤ wt x :=
  Nat.sInf_le ⟨x + g, h, by rw [w2_cancel]⟩

/-- A lightest word of the coset. -/
theorem exists_leader (R : Code β) (g : Word β) : ∃ f, f + g ∈ R ∧ wt f = cosetDist R g := by
  obtain ⟨r, hr, h⟩ := cosetDist_spec R g
  refine ⟨g + r, ?_, h⟩
  rwa [add_comm g r, add_assoc, w2_self, add_zero]

theorem cosetDist_pos {R : Code β} {g : Word β} (hg : g ∉ R) : 0 < cosetDist R g := by
  obtain ⟨f, hf, h⟩ := exists_leader R g
  rw [← h]
  refine wt_pos fun h0 => hg ?_
  rwa [h0, zero_add] at hf

theorem outer_unique {R : Code β} {g x : Word β} (hg : g ∉ R) {s t : ZMod 2}
    (h1 : x + s • g ∈ R) (h2 : x + t • g ∈ R) : s = t := by
  by_contra hne
  have h3 := R.sub_mem h1 h2
  rw [add_sub_add_left_eq_sub, ← sub_smul, zmod2_eq_one _ (sub_ne_zero.mpr hne), one_smul] at h3
  exact hg h3

end CosetDist

section Concat
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem mem_concat {A : Code α} {R : Code β} {g : Word β} {w : Word (α × β)} :
    w ∈ cosetConcat A R g ↔ ∃ a ∈ A, ∀ i, row w i + a i • g ∈ R := Iff.rfl

theorem row_prod (a : Word α) (f : Word β) (i : α) : row (prodWord a f) i = a i • f := rfl

/-- `a ↦ a ⊗ f`. -/
def liftMap (α : Type*) (f : Word β) : Word α →ₗ[ZMod 2] Word (α × β) where
  toFun a := prodWord a f
  map_add' a b := by
    funext p
    simp only [prodWord, Pi.add_apply, add_mul]
  map_smul' t a := by
    funext p
    simp only [prodWord, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]

/-- `r` placed in block `i`. -/
def putMap (i : α) : Word β →ₗ[ZMod 2] Word (α × β) where
  toFun r := prodWord (unitWord i) r
  map_add' a b := by
    funext p
    simp only [prodWord, Pi.add_apply, mul_add]
  map_smul' t a := by
    funext p
    simp only [prodWord, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem lift_mem {A : Code α} {R : Code β} {g f : Word β} (hf : f + g ∈ R) {a : Word α}
    (ha : a ∈ A) : prodWord a f ∈ cosetConcat A R g := by
  refine mem_concat.mpr ⟨a, ha, fun i => ?_⟩
  rw [row_prod, ← smul_add]
  exact R.smul_mem _ hf

theorem put_mem (A : Code α) {R : Code β} (g : Word β) {r : Word β} (hr : r ∈ R) (i : α) :
    prodWord (unitWord i) r ∈ cosetConcat A R g := by
  refine mem_concat.mpr ⟨0, A.zero_mem, fun k => ?_⟩
  rw [row_prod, Pi.zero_apply, zero_smul, add_zero]
  exact R.smul_mem _ hr

theorem residue_mem {R : Code β} {g f x : Word β} (hf : f + g ∈ R) {s : ZMod 2}
    (h : x + s • g ∈ R) : x + s • f ∈ R := by
  have e : x + s • f = (x + s • g) + s • (f + g) := by
    rw [smul_add, add_comm (s • f), ← add_assoc, add_assoc x, ← smul_add, w2_self, smul_zero,
      add_zero]
  rw [e]
  exact R.add_mem h (R.smul_mem _ hf)

theorem decompose (w : Word (α × β)) (a : Word α) (f : Word β) :
    w = prodWord a f + ∑ i, prodWord (unitWord i) (row w i + a i • f) := by
  funext p
  obtain ⟨i, j⟩ := p
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · show w (i, j) = a i * f j + unitWord i i * (w (i, j) + a i * f j)
    rw [unitWord_self, one_mul, add_comm (w (i, j)), ← add_assoc, z2_add_self, zero_add]
  · intro k _ hk
    show unitWord k i * _ = 0
    rw [unitWord_ne (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem wt_row_le (w : Word (α × β)) (i : α) : wt (row w i) ≤ wt w := by
  rw [wt_rows]
  exact Finset.single_le_sum (f := fun i => wt (row w i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem outer_weight {R : Code β} {g : Word β} {w : Word (α × β)} {a : Word α}
    (h : ∀ i, row w i + a i • g ∈ R) : cosetDist R g * wt a ≤ wt w := by
  rw [wt_rows, wt_eq_sum a, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ha : a i ≠ 0
  · rw [if_pos ha, mul_one]
    have h1 := h i
    rw [zmod2_eq_one _ ha, one_smul] at h1
    exact cosetDist_le h1
  · rw [if_neg ha, mul_zero]
    exact Nat.zero_le _

/-! ### Distance -/

theorem concat_distance {A : Code α} {R : Code β} {g : Word β} (hg : g ∉ R) (hA : A ≠ ⊥) :
    (R ≠ ⊥ → minDist (cosetConcat A R g) = min (minDist R) (cosetDist R g * minDist A)) ∧
    (R = ⊥ → minDist (cosetConcat A R g) = cosetDist R g * minDist A) := by
  obtain ⟨f, hf, hfw⟩ := exists_leader R g
  obtain ⟨a, ha, ha0, haw⟩ := exists_minWord hA
  have hf0 : f ≠ 0 := by
    apply ne_zero_of_wt
    rw [hfw]
    exact (cosetDist_pos hg).ne'
  have up : minDist (cosetConcat A R g) ≤ cosetDist R g * minDist A := by
    refine (minDist_le (lift_mem hf ha) (prodWord_ne_zero ha0 hf0)).trans (le_of_eq ?_)
    rw [wt_prodWord, hfw, haw, mul_comm]
  have hne : cosetConcat A R g ≠ ⊥ := fun h => prodWord_ne_zero ha0 hf0
    ((Submodule.mem_bot (ZMod 2)).mp (h ▸ lift_mem hf ha))
  obtain ⟨w, hw, hw0, hww⟩ := exists_minWord hne
  obtain ⟨b, hb, h⟩ := mem_concat.mp hw
  have hlow : b ≠ 0 → cosetDist R g * minDist A ≤ minDist (cosetConcat A R g) := by
    intro hb0
    rw [← hww]
    exact (Nat.mul_le_mul_left _ (minDist_le hb hb0)).trans (outer_weight h)
  have hin : b = 0 → ∃ r ∈ R, r ≠ 0 ∧ wt r ≤ minDist (cosetConcat A R g) := by
    intro hb0
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hw0
    refine ⟨row w p.1, ?_, fun h0 => hp (congrFun h0 p.2), ?_⟩
    · have h1 := h p.1
      rwa [hb0, Pi.zero_apply, zero_smul, add_zero] at h1
    · rw [← hww]
      exact wt_row_le w p.1
  constructor
  · intro hR
    refine le_antisymm (le_min ?_ up) ?_
    · obtain ⟨r, hr, hr0, hrw⟩ := exists_minWord hR
      obtain ⟨i, _⟩ := Function.ne_iff.mp ha0
      have hu : (unitWord i : Word α) ≠ 0 := fun h0 =>
        z2_one_ne ((unitWord_self i).symm.trans (congrFun h0 i))
      refine (minDist_le (put_mem A g hr i) (prodWord_ne_zero hu hr0)).trans ?_
      rw [wt_prodWord, hrw]
      exact (Nat.mul_le_mul_right _ (wt_unit_le i)).trans (le_of_eq (one_mul _))
    · by_cases hb0 : b = 0
      · obtain ⟨r, hr, hr0, hrw⟩ := hin hb0
        exact (min_le_left _ _).trans ((minDist_le hr hr0).trans hrw)
      · exact (min_le_right _ _).trans (hlow hb0)
  · intro hR
    refine le_antisymm up (hlow fun hb0 => ?_)
    obtain ⟨r, hr, hr0, _⟩ := hin hb0
    rw [hR] at hr
    exact hr0 ((Submodule.mem_bot (ZMod 2)).mp hr)

/-! ### Spanning weight -/

theorem concat_span_upper (A : Code α) (R : Code β) (g : Word β) :
    spanWeight (cosetConcat A R g) ≤ max (spanWeight R) (cosetDist R g * spanWeight A) := by
  obtain ⟨f, hf, hfw⟩ := exists_leader R g
  set K := max (spanWeight R) (cosetDist R g * spanWeight A) with hK
  have h1 : A ≤ (low (cosetConcat A R g) K).comap (liftMap α f) := by
    conv_lhs => rw [← low_spanWeight A]
    refine Submodule.span_le.mpr fun c hc => ?_
    refine mem_low (lift_mem hf hc.1) ?_
    rw [wt_prodWord, hfw, mul_comm]
    exact (Nat.mul_le_mul_left _ hc.2).trans (le_max_right _ _)
  have h2 : ∀ i, R ≤ (low (cosetConcat A R g) K).comap (putMap (α := α) i) := by
    intro i
    conv_lhs => rw [← low_spanWeight R]
    refine Submodule.span_le.mpr fun r hr => ?_
    refine mem_low (put_mem A g hr.1 i) ?_
    rw [wt_prodWord]
    refine (Nat.mul_le_mul_right _ (wt_unit_le i)).trans ?_
    rw [one_mul]
    exact hr.2.trans (le_max_left _ _)
  refine spanWeight_le fun w hw => ?_
  obtain ⟨a, ha, h⟩ := mem_concat.mp hw
  rw [decompose w a f]
  exact Submodule.add_mem _ (h1 ha)
    (Submodule.sum_mem _ fun i _ => h2 i (residue_mem hf (h i)))

theorem concat_span_outer {A : Code α} {R : Code β} {g : Word β} (hg : g ∉ R) :
    cosetDist R g * spanWeight A ≤ spanWeight (cosetConcat A R g) := by
  set k := spanWeight (cosetConcat A R g) with hk
  have hδ := cosetDist_pos hg
  obtain ⟨f, hf, _⟩ := exists_leader R g
  have h1 : cosetConcat A R g ≤ cosetConcat (low A (k / cosetDist R g)) R g := by
    conv_lhs => rw [← low_spanWeight (cosetConcat A R g)]
    refine Submodule.span_le.mpr fun w hw => ?_
    obtain ⟨a, ha, h⟩ := mem_concat.mp hw.1
    refine mem_concat.mpr ⟨a, mem_low ha ?_, h⟩
    rw [Nat.le_div_iff_mul_le hδ, mul_comm]
    exact (outer_weight h).trans hw.2
  have h2 : A ≤ low A (k / cosetDist R g) := by
    intro a ha
    obtain ⟨b, hb, h⟩ := mem_concat.mp (h1 (lift_mem hf ha))
    have hab : a = b := by
      funext i
      refine outer_unique hg (x := row (prodWord a f) i) ?_ (h i)
      rw [row_prod, ← smul_add]
      exact R.smul_mem _ hf
    exact hab ▸ hb
  have h3 := spanWeight_le h2
  rw [Nat.le_div_iff_mul_le hδ, mul_comm] at h3
  exact h3

theorem exists_missing {A : Code α} (hA : A ≠ ⊤) : ∃ i, (unitWord i : Word α) ∉ A := by
  by_contra hall
  push Not at hall
  refine hA (eq_top_iff.mpr fun x _ => ?_)
  have hx : x = ∑ i, x i • unitWord i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, unitWord_self, smul_eq_mul, mul_one]
    · intro k _ hk
      rw [Pi.smul_apply, unitWord_ne (Ne.symm hk), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hx]
  exact A.sum_mem fun i _ => A.smul_mem _ (hall i)

theorem concat_span_inner {A : Code α} {R : Code β} {g : Word β} (hg : g ∉ R)
    (hA : A ≠ ⊤) : spanWeight R ≤ spanWeight (cosetConcat A R g) := by
  set k := spanWeight (cosetConcat A R g) with hk
  obtain ⟨f, hf, hfw⟩ := exists_leader R g
  obtain ⟨i, hi⟩ := exists_missing hA
  let S : Code (α × β) :=
    { carrier := {w | ∃ a ∈ A, (∀ l, row w l + a l • g ∈ R) ∧ row w i + a i • f ∈ low R k}
      zero_mem' := by
        refine ⟨0, A.zero_mem, fun l => ?_, ?_⟩
        · have e : row (0 : Word (α × β)) l + (0 : Word α) l • g = 0 := by
            funext j
            simp [row]
          rw [e]
          exact R.zero_mem
        · have e : row (0 : Word (α × β)) i + (0 : Word α) i • f = 0 := by
            funext j
            simp [row]
          rw [e]
          exact Submodule.zero_mem _
      add_mem' := by
        rintro w w' ⟨a, ha, h, h0⟩ ⟨a', ha', h', h0'⟩
        have e : ∀ l (y : Word β), row (w + w') l + (a + a') l • y =
            (row w l + a l • y) + (row w' l + a' l • y) := by
          intro l y
          funext j
          simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        refine ⟨a + a', A.add_mem ha ha', fun l => ?_, ?_⟩
        · rw [e]
          exact R.add_mem (h l) (h' l)
        · rw [e]
          exact Submodule.add_mem _ h0 h0'
      smul_mem' := by
        rintro t w ⟨a, ha, h, h0⟩
        have e : ∀ l (y : Word β), row (t • w) l + (t • a) l • y =
            t • (row w l + a l • y) := by
          intro l y
          funext j
          simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        refine ⟨t • a, A.smul_mem t ha, fun l => ?_, ?_⟩
        · rw [e]
          exact R.smul_mem t (h l)
        · rw [e]
          exact Submodule.smul_mem _ t h0 }
  have h1 : cosetConcat A R g ≤ S := by
    conv_lhs => rw [← low_spanWeight (cosetConcat A R g)]
    refine Submodule.span_le.mpr fun w hw => ?_
    obtain ⟨a, ha, h⟩ := mem_concat.mp hw.1
    refine ⟨a, ha, h, mem_low (residue_mem hf (h i)) ?_⟩
    rcases z2_cases (a i) with h0 | h0
    · rw [h0, zero_smul, add_zero]
      exact (wt_row_le w i).trans hw.2
    · have hne : a ≠ unitWord i := fun e => hi (e ▸ ha)
      obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
      have hli : l ≠ i := by
        rintro rfl
        exact hl (h0.trans (unitWord_self l).symm)
      have hal : a l = 1 := by
        refine zmod2_eq_one _ fun e => hl ?_
        rw [e, unitWord_ne hli]
      have h2 := h l
      rw [hal, one_smul] at h2
      have h3 := cosetDist_le h2
      have h4 : wt (row w i) + wt (row w l) ≤ wt w := by
        rw [wt_rows, ← Finset.sum_pair (f := fun i => wt (row w i)) (Ne.symm hli)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h5 : wt (row w i + a i • f) ≤ wt (row w i) + wt f := by
        rw [h0, one_smul]
        refine (wt_le_card (diffSites (row w i) 0 ∪ diffSites f 0) fun j hj => ?_).trans
          (Finset.card_union_le _ _)
        rw [Finset.mem_union, not_or, mem_supp, mem_supp, not_not, not_not] at hj
        rw [Pi.add_apply, hj.1, hj.2, add_zero]
      rw [hfw] at h5
      have h6 := hw.2
      omega
  refine spanWeight_le fun r hr => ?_
  obtain ⟨a, _, h, h0⟩ := h1 (put_mem A g hr i)
  have ha : a i = 0 := by
    refine outer_unique hg (h i) ?_
    rw [zero_smul, add_zero, row_prod]
    exact R.smul_mem _ hr
  rw [ha, zero_smul, add_zero, row_prod, unitWord_self, one_smul] at h0
  exact h0

theorem concat_span {A : Code α} {R : Code β} {g : Word β} (hg : g ∉ R)
    (h : A ≠ ⊤ ∨ R = ⊥) : spanWeight (cosetConcat A R g) =
      max (spanWeight R) (cosetDist R g * spanWeight A) := by
  refine le_antisymm (concat_span_upper A R g) (max_le ?_ (concat_span_outer hg))
  rcases h with h | h
  · exact concat_span_inner hg h
  · rw [h, spanWeight_bot]
    exact Nat.zero_le _

theorem mem_block (R : Code β) (g x : Word β) :
    x ∈ R ⊔ Submodule.span (ZMod 2) {g} ↔ ∃ t : ZMod 2, x + t • g ∈ R := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    refine ⟨t, ?_⟩
    rw [add_assoc, w2_self, add_zero]
    exact hr
  · rintro ⟨t, h⟩
    refine ⟨x + t • g, h, t • g, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g), ?_⟩
    rw [add_assoc, w2_self, add_zero]

theorem concat_span_top {A : Code α} {R : Code β} {g : Word β} (hA : A = ⊤) (i₀ : α) :
    spanWeight (cosetConcat A R g) = spanWeight (R ⊔ Submodule.span (ZMod 2) {g}) := by
  set B := R ⊔ Submodule.span (ZMod 2) {g} with hB
  have hmem : ∀ w : Word (α × β), w ∈ cosetConcat A R g ↔ ∀ i, row w i ∈ B := by
    intro w
    constructor
    · intro hw i
      obtain ⟨a, _, h⟩ := mem_concat.mp hw
      exact (mem_block R g _).mpr ⟨a i, h i⟩
    · intro h
      have h' := fun i => (mem_block R g _).mp (h i)
      choose a ha using h'
      exact mem_concat.mpr ⟨a, hA ▸ Submodule.mem_top, ha⟩
  have hput : ∀ {r : Word β}, r ∈ B → ∀ i, prodWord (unitWord i) r ∈ cosetConcat A R g := by
    intro r hr i
    refine (hmem _).mpr fun k => ?_
    rw [row_prod]
    exact B.smul_mem _ hr
  refine le_antisymm (spanWeight_le fun w hw => ?_) ?_
  · have h2 : ∀ i, B ≤ (low (cosetConcat A R g) (spanWeight B)).comap (putMap (α := α) i) := by
      intro i
      conv_lhs => rw [← low_spanWeight B]
      refine Submodule.span_le.mpr fun r hr => ?_
      refine mem_low (hput hr.1 i) ?_
      rw [wt_prodWord]
      refine (Nat.mul_le_mul_right _ (wt_unit_le i)).trans ?_
      rw [one_mul]
      exact hr.2
    rw [decompose w 0 0]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => h2 i ?_)
    · have e : prodWord (0 : Word α) (0 : Word β) = 0 := by
        funext p
        exact zero_mul _
      rw [e]
      exact Submodule.zero_mem _
    · rw [smul_zero, add_zero]
      exact (hmem w).mp hw i
  · set k := spanWeight (cosetConcat A R g) with hk
    let ev : Word (α × β) →ₗ[ZMod 2] Word β :=
      { toFun := fun w => row w i₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : cosetConcat A R g ≤ (low B k).comap ev := by
      conv_lhs => rw [← low_spanWeight (cosetConcat A R g)]
      refine Submodule.span_le.mpr fun w hw => ?_
      exact mem_low ((hmem w).mp hw.1 i₀) ((wt_row_le w i₀).trans hw.2)
    refine spanWeight_le fun r hr => ?_
    have h2 : row (prodWord (unitWord i₀) r) i₀ ∈ low B k := h1 (hput hr i₀)
    rwa [row_prod, unitWord_self, one_smul] at h2

/-! ### The dual -/

theorem dot_add_right (u x y : Word β) :
    ∑ j, u j * (x + y) j = ∑ j, u j * x j + ∑ j, u j * y j := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_add_left (u v x : Word β) :
    ∑ j, (u + v) j * x j = ∑ j, u j * x j + ∑ j, v j * x j := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_smul_right (t : ZMod 2) (u x : Word β) :
    ∑ j, u j * (t • x) j = t * ∑ j, u j * x j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_smul_left (t : ZMod 2) (u x : Word β) :
    ∑ j, (t • u) j * x j = t * ∑ j, u j * x j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_rows (u w : Word (α × β)) :
    ∑ p, u p * w p = ∑ i, ∑ j, row u i j * row w i j := Fintype.sum_prod_type _

theorem mem_dual_block {R : Code β} {g v : Word β} :
    v ∈ dualCode (R ⊔ Submodule.span (ZMod 2) {g}) ↔
      v ∈ dualCode R ∧ ∑ j, v j * g j = 0 := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (Submodule.mem_sup_left hr),
      h g (Submodule.mem_sup_right (Submodule.mem_span_singleton_self g))⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨t, ht⟩ := (mem_block R g x).mp hx
    have h3 := h1 _ ht
    rwa [dot_add_right, dot_smul_right, h2, mul_zero, add_zero] at h3

theorem concat_dual (A : Code α) {R : Code β} {g g' : Word β} (hg' : g' ∈ dualCode R)
    (h1 : ∑ j, g j * g' j = 1) :
    dualCode (cosetConcat A R g) = cosetConcat (dualCode A)
      (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' := by
  have h1' : ∑ j, g' j * g j = 1 := by rw [dot_comm]; exact h1
  apply le_antisymm
  · intro w hw
    let b : Word α := fun i => ∑ j, row w i j * g j
    have hrow : ∀ i, row w i ∈ dualCode R := by
      intro i r hr
      have h2 := hw _ (put_mem A g hr i)
      rw [dot_rows, Finset.sum_eq_single i] at h2
      · rw [row_prod, unitWord_self, one_smul] at h2
        exact h2
      · intro k _ hk
        rw [row_prod, unitWord_ne hk, zero_smul]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine mem_concat.mpr ⟨b, fun a ha => ?_, fun i => mem_dual_block.mpr ⟨?_, ?_⟩⟩
    · have hm : prodWord a g ∈ cosetConcat A R g :=
        lift_mem (by rw [w2_self]; exact R.zero_mem) ha
      have h2 := hw _ hm
      rw [dot_rows] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [row_prod, dot_smul_right, mul_comm]
    · exact Submodule.add_mem _ (hrow i) (Submodule.smul_mem _ _ hg')
    · rw [dot_add_left, dot_smul_left, h1', mul_one]
      exact z2_add_self _
  · intro w hw c hc
    obtain ⟨b, hb, h⟩ := mem_concat.mp hw
    obtain ⟨a, ha, h'⟩ := mem_concat.mp hc
    rw [dot_rows, ← hb a ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k1, k2⟩ := mem_dual_block.mp (h i)
    have k3 := k1 _ (h' i)
    have k4 := hg' _ (h' i)
    rw [dot_add_right, dot_smul_right] at k3 k4
    rw [k2, mul_zero, add_zero, dot_add_left, dot_smul_left] at k3
    rw [h1', mul_one] at k4
    rw [z2_eq_of_add _ _ k3, z2_eq_of_add _ _ k4]

theorem coset_dual_min {R : Code β} {g g' : Word β} (hg' : g' ∈ dualCode R)
    (h1 : ∑ j, g j * g' j = 1) :
    cosetDist (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' =
      sInf {w | ∃ y ∈ dualCode R, y ∉ dualCode (R ⊔ Submodule.span (ZMod 2) {g}) ∧
        wt y = w} := by
  have h1' : ∑ j, g' j * g j = 1 := by rw [dot_comm]; exact h1
  unfold cosetDist
  congr 1
  ext t
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k1, k2⟩ := mem_dual_block.mp hr
    refine ⟨g' + r, Submodule.add_mem _ hg' k1, fun h => ?_, rfl⟩
    have k3 := (mem_dual_block.mp h).2
    rw [dot_add_left, h1', k2, add_zero] at k3
    exact z2_one_ne k3
  · rintro ⟨y, hy, hny, rfl⟩
    refine ⟨y + g', mem_dual_block.mpr ⟨Submodule.add_mem _ hy hg', ?_⟩, by rw [w2_cancel]⟩
    have k : ∑ j, y j * g j = 1 :=
      zmod2_eq_one _ fun h => hny (mem_dual_block.mpr ⟨hy, h⟩)
    rw [dot_add_left, h1', k]
    exact z2_add_self _

theorem dual_ne_top {A : Code α} (hA : A ≠ ⊥) : dualCode A ≠ ⊤ := by
  intro h
  refine hA ((Submodule.eq_bot_iff A).mpr fun a ha => ?_)
  funext i
  have h1 : (unitWord i : Word α) ∈ dualCode A := h ▸ Submodule.mem_top
  have h2 := h1 a ha
  rwa [sum_unitWord] at h2

theorem concat_dualOrder {A : Code α} {R : Code β} {g g' : Word β} (hg' : g' ∈ dualCode R)
    (h1 : ∑ j, g j * g' j = 1) (hA : A ≠ ⊥) : dualOrder (cosetConcat A R g) =
      max (spanWeight (dualCode (R ⊔ Submodule.span (ZMod 2) {g})))
        (cosetDist (dualCode (R ⊔ Submodule.span (ZMod 2) {g})) g' * dualOrder A) := by
  have hn : g' ∉ dualCode (R ⊔ Submodule.span (ZMod 2) {g}) := by
    intro h
    have k := (mem_dual_block.mp h).2
    rw [dot_comm, h1] at k
    exact z2_one_ne k
  show spanWeight (dualCode (cosetConcat A R g)) = _
  rw [concat_dual A hg' h1, concat_span hn (Or.inl (dual_ne_top hA))]
  rfl

end Concat

end Nightfall.GeometryOfStatistics
