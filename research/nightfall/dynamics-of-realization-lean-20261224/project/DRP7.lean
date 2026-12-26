import DRS7
import DRLib

/-! # Section 7: proofs -/

open MeasureTheory

namespace Nightfall.Realization

variable {A E : Type} [Fintype E]

/-- Induction for finite nonnegative combinations. -/
theorem cone_induction {F : Type} [AddCommGroup F] [Module ℝ F] {s : Set F} {P : F → Prop}
    (h1 : ∀ x ∈ s, P x) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : ℝ) x, 0 ≤ c → P x → P (c • x)) {x : F}
    (hx : x ∈ Submodule.span {c : ℝ // 0 ≤ c} s) : P x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact h1 x h
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c.1 x c.2 hx

theorem cone_smul {F : Type} [AddCommGroup F] [Module ℝ F] (C : PointedCone ℝ F) {c : ℝ}
    (hc : 0 ≤ c) {x : F} (hx : x ∈ C) : c • x ∈ C :=
  PointedCone.smul_mem C hc hx

theorem Weights.le (M : Weights A E) (h v : List (A × E)) : M.w (h ++ v) ≤ M.w h := by
  classical
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v s ih =>
    refine le_trans ?_ ih
    rw [← M.sum (h ++ v) s.1, ← List.append_assoc]
    exact Finset.single_le_sum (f := fun e => M.w ((h ++ v) ++ [(s.1, e)]))
      (fun e _ => M.nonneg _) (Finset.mem_univ s.2)

theorem Weights.row_nil (M : Weights A E) (h : List (A × E)) : M.row h [] = M.w h := by
  simp [Weights.row]

theorem Weights.row_eq (M : Weights A E) {h : List (A × E)} (hh : 0 < M.w h) :
    M.row h = M.w h • M.nrow h := by
  funext v
  simp only [Weights.row, Weights.nrow, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem Weights.nrow_eq (M : Weights A E) (h : List (A × E)) :
    M.nrow h = (M.w h)⁻¹ • M.row h := by
  funext v
  simp only [Weights.row, Weights.nrow, Pi.smul_apply, smul_eq_mul]
  rw [div_eq_inv_mul]

theorem Weights.row_zero (M : Weights A E) {h : List (A × E)} (hh : ¬ 0 < M.w h) :
    M.row h = 0 := by
  funext v
  exact le_antisymm ((M.le h v).trans (not_lt.1 hh)) (M.nonneg _)

theorem Weights.row_mem (M : Weights A E) (h : List (A × E)) : M.row h ∈ M.C :=
  Submodule.subset_span ⟨h, rfl⟩

theorem Weights.C_bound (M : Weights A E) {x : List (A × E) → ℝ} (hx : x ∈ M.C) :
    ∀ v, 0 ≤ x v ∧ x v ≤ x [] := by
  refine cone_induction (P := fun x => ∀ v, 0 ≤ x v ∧ x v ≤ x []) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨h, rfl⟩ v
    rw [M.row_nil]
    exact ⟨M.nonneg _, M.le h v⟩
  · intro v; simp
  · intro x y hx hy v
    exact ⟨add_nonneg (hx v).1 (hy v).1, add_le_add (hx v).2 (hy v).2⟩
  · intro c x hc hx v
    exact ⟨mul_nonneg hc (hx v).1, mul_le_mul_of_nonneg_left (hx v).2 hc⟩

theorem pointed_of_bound {C : Set (List (A × E) → ℝ)} (h : ∀ x ∈ C, ∀ v, 0 ≤ x v ∧ x v ≤ x []) :
    ∀ x ∈ C, -x ∈ C → x = 0 := by
  intro x hx hx'
  funext v
  have h1 := (h x hx v).1
  have h2 := (h _ hx' v).1
  simp only [Pi.neg_apply] at h2
  exact le_antisymm (show x v ≤ (0 : ℝ) by linarith) h1

theorem Weights.pointed (M : Weights A E) :
    IsPointedCone (M.C : Set (List (A × E) → ℝ)) :=
  ⟨M.C.zero_mem, fun _ hx _ hy _ _ ha hb => M.C.add_mem (cone_smul _ ha hx) (cone_smul _ hb hy),
    pointed_of_bound fun _ hx => M.C_bound hx⟩

theorem Weights.C_sub_V (M : Weights A E) {x : List (A × E) → ℝ} (hx : x ∈ M.C) : x ∈ M.V :=
  cone_induction (P := fun x => x ∈ M.V) (fun _ h => Submodule.subset_span h) M.V.zero_mem
    (fun _ _ h1 h2 => M.V.add_mem h1 h2) (fun c _ _ h => M.V.smul_mem c h) hx

theorem Weights.generates (M : Weights A E) :
    Generates (M.C : Set (List (A × E) → ℝ)) M.V := by
  intro x
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x h => exact ⟨x, Submodule.subset_span h, 0, M.C.zero_mem, by simp⟩
    | zero => exact ⟨0, M.C.zero_mem, 0, M.C.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact ⟨a + c, M.C.add_mem ha hc, b + d, M.C.add_mem hb hd, by abel⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rcases le_total 0 c with h | h
      · exact ⟨c • a, cone_smul _ h ha, c • b, cone_smul _ h hb, smul_sub _ _ _⟩
      · refine ⟨(-c) • b, cone_smul _ (by linarith) hb, (-c) • a, cone_smul _ (by linarith) ha, ?_⟩
        rw [smul_sub, neg_smul, neg_smul]; abel
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact M.V.sub_mem (M.C_sub_V hy) (M.C_sub_V hz)

/-- The normalized rows. -/
def Weights.K (M : Weights A E) : Set (List (A × E) → ℝ) := {k | ∃ h, 0 < M.w h ∧ k = M.nrow h}

theorem Weights.V_eq (M : Weights A E) : M.V = Submodule.span ℝ M.K := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    by_cases hh : 0 < M.w h
    · rw [M.row_eq hh]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh, rfl⟩)
    · rw [M.row_zero hh]; exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [M.nrow_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

theorem Weights.C_eq (M : Weights A E) : M.C = Submodule.span {c : ℝ // 0 ≤ c} M.K := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    by_cases hh : 0 < M.w h
    · rw [M.row_eq hh]
      exact cone_smul (Submodule.span {c : ℝ // 0 ≤ c} M.K) hh.le
        (Submodule.subset_span ⟨h, hh, rfl⟩)
    · rw [M.row_zero hh]; exact Submodule.zero_mem _
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [M.nrow_eq]
    exact cone_smul M.C (inv_nonneg.2 hh.le) (M.row_mem h)

theorem Weights.nrow_nil (M : Weights A E) {h : List (A × E)} (hh : 0 < M.w h) :
    M.nrow h [] = 1 := by
  simp only [Weights.nrow, List.append_nil]
  exact div_self hh.ne'

theorem Weights.base_eq (M : Weights A E) :
    baseOf (M.C : Set (List (A × E) → ℝ)) = convexHull ℝ M.K := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, h1⟩
    have key : x = 0 ∨ (0 < x [] ∧ (x [])⁻¹ • x ∈ convexHull ℝ M.K) := by
      have hx' : x ∈ Submodule.span {c : ℝ // 0 ≤ c} M.K := by rw [← M.C_eq]; exact hx
      refine cone_induction (P := fun x : List (A × E) → ℝ =>
        x = 0 ∨ (0 < x [] ∧ (x [])⁻¹ • x ∈ convexHull ℝ M.K)) ?_ (Or.inl rfl) ?_ ?_ hx'
      · rintro _ ⟨h, hh, rfl⟩
        right
        rw [M.nrow_nil hh]
        exact ⟨one_pos, by rw [inv_one, one_smul]; exact subset_convexHull ℝ _ ⟨h, hh, rfl⟩⟩
      · rintro x y (rfl | ⟨hx, hx'⟩) (rfl | ⟨hy, hy'⟩)
        · left; simp
        · right; simpa using ⟨hy, hy'⟩
        · right; simpa using ⟨hx, hx'⟩
        · right
          have hs : 0 < x [] + y [] := add_pos hx hy
          refine ⟨hs, ?_⟩
          have := (convex_convexHull ℝ M.K) hx' hy' (a := x [] / (x [] + y []))
            (b := y [] / (x [] + y [])) (by positivity) (by positivity) (by field_simp)
          convert this using 1
          funext v
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          field_simp
      · rintro c x hc (rfl | ⟨hx, hx'⟩)
        · left; simp
        · rcases hc.eq_or_lt with rfl | hc
          · left; simp
          · right
            refine ⟨mul_pos hc hx, ?_⟩
            convert hx' using 1
            funext v
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp
    rcases key with rfl | ⟨_, h⟩
    · simp at h1
    · rwa [h1, inv_one, one_smul] at h
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨h, hh, rfl⟩
      refine ⟨?_, M.nrow_nil hh⟩
      rw [M.nrow_eq]
      exact cone_smul M.C (inv_nonneg.2 hh.le) (M.row_mem h)
    · rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ a b ha hb hab
      refine ⟨M.C.add_mem (cone_smul _ ha hx) (cone_smul _ hb hy), ?_⟩
      simp [hx1, hy1, hab]

theorem proof_7_1 : claim_7_1 := by
  intro A E _ M
  exact ⟨fun h v => ⟨M.nonneg _, M.le h v⟩, M.V_eq, M.C_eq, M.base_eq, M.pointed, M.generates,
    fun x hx => M.C_bound hx⟩

/-! ### Theorem 7.2 -/

theorem shift_row (M : Weights A E) (s : A × E) (h : List (A × E)) :
    shift s (M.row h) = M.row (h ++ [s]) := by
  funext v; simp [shift, Weights.row]

theorem shift_C (M : Weights A E) (s : A × E) {x : List (A × E) → ℝ} (hx : x ∈ M.C) :
    shift s x ∈ M.C := by
  refine cone_induction (P := fun x => shift s x ∈ M.C) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨h, rfl⟩; rw [shift_row]; exact M.row_mem _
  · rw [map_zero]; exact M.C.zero_mem
  · intro x y hx hy; rw [map_add]; exact M.C.add_mem hx hy
  · intro c x hc hx; rw [map_smul]; exact cone_smul _ hc hx

theorem shift_continuous (s : A × E) : Continuous (shift s) :=
  continuous_pi fun v => continuous_apply (s :: v)

theorem shift_sum_C (M : Weights A E) (a : A) {x : List (A × E) → ℝ} (hx : x ∈ M.C) :
    ∑ e, shift (a, e) x [] = x [] := by
  refine cone_induction (P := fun x => ∑ e, shift (a, e) x [] = x []) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨h, rfl⟩
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, Weights.row, List.append_nil]
    exact M.sum h a
  · simp [shift]
  · intro x y hx hy
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, hx, hy]
  · intro c x _ hx
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx]

theorem Weights.hat_bound (M : Weights A E) {x : List (A × E) → ℝ}
    (hx : x ∈ closure (M.C : Set (List (A × E) → ℝ))) : ∀ v, 0 ≤ x v ∧ x v ≤ x [] := by
  have hcl : IsClosed {x : List (A × E) → ℝ | ∀ v, 0 ≤ x v ∧ x v ≤ x []} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => (isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_le (continuous_apply v) (continuous_apply []))
  exact closure_minimal (fun x hx => M.C_bound hx) hcl hx

theorem Weights.hat_compact (M : Weights A E) :
    IsCompact (baseOf (closure (M.C : Set (List (A × E) → ℝ)))) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : List (A × E) => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · exact isClosed_closure.inter (isClosed_eq (continuous_apply []) continuous_const)
  · rintro x ⟨hx, h1⟩ v _
    have := M.hat_bound hx v
    rw [h1] at this
    exact this

theorem wordMap_append {V : Type} [AddCommGroup V] [Module ℝ V] {L : Type} (T : L → V →ₗ[ℝ] V) :
    ∀ (h v : List L) (x : V), wordMap T (h ++ v) x = wordMap T v (wordMap T h x)
  | [], _, _ => rfl
  | e :: h, v, x => wordMap_append T h v (T e x)

theorem proof_7_2 : claim_7_2 := by
  intro A E _ M _ Ĉ
  have hCsub : (M.C : Set (List (A × E) → ℝ)) ⊆ Ĉ := subset_closure
  have hVcl : IsClosed (M.V : Set (List (A × E) → ℝ)) := M.V.closed_of_finiteDimensional
  have hĈV : Ĉ ⊆ M.V := closure_minimal (fun x hx => M.C_sub_V hx) hVcl
  have hsh : ∀ s, ∀ x ∈ Ĉ, shift s x ∈ Ĉ := fun s x hx =>
    map_mem_closure (shift_continuous s) hx fun y hy => shift_C M s hy
  refine ⟨⟨M.pointed, M.generates, fun x hx => ⟨hCsub hx.1, hx.2⟩, hĈV, isClosed_closure,
    ⟨hCsub M.C.zero_mem, ?_, pointed_of_bound fun _ hx => M.hat_bound hx⟩, ?_, M.hat_compact⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb
    refine map_mem_closure₂ (f := fun x y : List (A × E) → ℝ => a • x + b • y) (by fun_prop) hx hy ?_
    intro x hx y hy
    exact M.C.add_mem (cone_smul _ ha hx) (cone_smul _ hb hy)
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, h⟩ := (M.generates x).1 hx
      exact ⟨y, hCsub hy, z, hCsub hz, h⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact M.V.sub_mem (hĈV hy) (hĈV hz)
  · intro hcl
    have : Ĉ = M.C := hcl.closure_eq
    exact ⟨by rw [this], by rw [← this]; exact M.hat_compact⟩
  · intro hfin
    have hK : M.K.Finite := by
      refine (hfin.image fun x => (x [])⁻¹ • x).subset ?_
      rintro _ ⟨h, _, rfl⟩
      exact ⟨M.row h, ⟨h, rfl⟩, by simp only [M.row_nil]; rw [M.nrow_eq]⟩
    have hcomp : IsCompact (baseOf (M.C : Set (List (A × E) → ℝ))) := by
      rw [M.base_eq]; first | exact hK.isCompact_convexHull ℝ | exact hK.isCompact_convexHull (𝕜 := ℝ)
    have heq : (M.C : Set (List (A × E) → ℝ)) = {y | ∃ a : ℝ, 0 ≤ a ∧
        ∃ b ∈ baseOf (M.C : Set (List (A × E) → ℝ)), y = a • b} := by
      ext x
      constructor
      · intro hx
        have hb := M.C_bound hx
        rcases (hb []).1.eq_or_lt with h0 | h0
        · have hz : x = 0 := by
            funext v; exact le_antisymm ((hb v).2.trans h0.symm.le) (hb v).1
          have h1 : (0 : ℝ) < M.w [] := by rw [M.nil]; exact one_pos
          refine ⟨0, le_rfl, M.nrow [], ⟨?_, M.nrow_nil h1⟩, by rw [hz, zero_smul]⟩
          rw [M.nrow_eq]; exact cone_smul M.C (inv_nonneg.2 h1.le) (M.row_mem _)
        · refine ⟨x [], h0.le, (x [])⁻¹ • x, ⟨cone_smul M.C (inv_nonneg.2 h0.le) hx, ?_⟩, ?_⟩
          · simp only [Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ h0.ne'
          · rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact cone_smul M.C ha hb.1
    rw [heq]
    exact isClosed_cone_of_base (fun x : List (A × E) → ℝ => x []) (continuous_apply [])
      (fun a x => rfl) _ hcomp fun b hb => hb.2
  · intro s
    refine ⟨fun x hx => shift_C M s hx, hsh s, shift_row M s, fun h h0 h1 => ?_⟩
    rw [M.nrow_eq, map_smul, shift_row, M.row_eq h1, smul_smul, div_eq_inv_mul]
  · intro h s _ h1
    rw [M.nrow_eq, map_smul, shift_row, M.row_zero (by rw [h1]; exact lt_irrefl _), smul_zero]
  · intro a x hx
    have hcl : IsClosed {x : List (A × E) → ℝ | ∑ e, shift (a, e) x [] = x []} :=
      isClosed_eq (by simp only [shift, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop)
        (continuous_apply [])
    exact closure_minimal (fun x hx => shift_sum_C M a hx) hcl hx
  · intro W _ _ S v₀ u hu R
    let Ψ : W →ₗ[ℝ] (List (A × E) → ℝ) := LinearMap.pi fun v => u.comp (wordMap S v)
    have hΨ : ∀ h, Ψ (wordMap S h v₀) = M.row h := by
      intro h; funext v
      show u (wordMap S v (wordMap S h v₀)) = M.w (h ++ v)
      rw [← wordMap_append, hu]
    have hmap : R.map Ψ = M.V := by
      rw [Submodule.map_span, Weights.V]
      congr 1
      ext x
      constructor
      · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, (hΨ h).symm⟩
      · rintro ⟨h, rfl⟩; exact ⟨_, ⟨h, rfl⟩, hΨ h⟩
    let Φ : R →ₗ[ℝ] M.V := Ψ.restrict fun x hx => hmap ▸ Submodule.mem_map_of_mem hx
    have hsurj : Function.Surjective Φ := by
      rintro ⟨y, hy⟩
      rw [← hmap] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, rfl⟩
    refine ⟨LinearMap.rank_le_of_surjective Φ hsurj, fun hr => ?_⟩
    have hfin : FiniteDimensional ℝ R := 
      Module.rank_lt_aleph0_iff.1 (by rw [hr]; exact Module.rank_lt_aleph0 ℝ M.V)
    have hinj : Function.Injective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank, Module.finrank, hr])).2 hsurj
    refine ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, ?_, ?_, ?_⟩
    · intro h x hx
      show Ψ (x : W) = _
      rw [hx, hΨ]
    · intro s x y hxy
      show Ψ (y : W) = shift s (Ψ (x : W))
      rw [hxy]; rfl
    · intro x; rfl

/-! ### Proposition 7.3 -/

/-- Likelihood of a binary word for the hidden parameter `q`. -/
noncomputable def lik (q : ℝ) (v : List (Unit × Bool)) : ℝ :=
  (v.map fun s => if s.2 then q else 1 - q).prod

theorem lik_append (q : ℝ) (h v : List (Unit × Bool)) : lik q (h ++ v) = lik q h * lik q v := by
  simp [lik]

theorem lik_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (v : List (Unit × Bool)) : 0 < lik q v := by
  refine List.prod_pos fun x hx => ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> linarith

/-- The mixture of two coins. -/
noncomputable def coinMix : Weights Unit Bool where
  w h := (lik (1 / 3) h + lik (2 / 3) h) / 2
  nonneg h := by
    have := lik_pos (q := 1 / 3) (by norm_num) (by norm_num) h
    have := lik_pos (q := 2 / 3) (by norm_num) (by norm_num) h
    positivity
  nil := by norm_num [lik]
  sum h a := by
    simp only [Fintype.sum_bool, lik_append]
    simp only [lik, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, if_true,
      Bool.false_eq_true, if_false]
    ring

theorem coin_row (h : List (Unit × Bool)) : coinMix.row h =
    (lik (1 / 3) h / 2) • lik (1 / 3) + (lik (2 / 3) h / 2) • lik (2 / 3) := by
  funext v
  simp only [Weights.row, coinMix, lik_append, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem coin_li {a b : ℝ} (h : a • lik (1 / 3) + b • lik (2 / 3) = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h []
  have h1 := congrFun h [((), true)]
  simp [lik] at h0 h1
  constructor <;> linarith

theorem coin_mem {x : List (Unit × Bool) → ℝ} : x ∈ coinMix.C ↔
    x = 0 ∨ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x = a • lik (1 / 3) + b • lik (2 / 3) := by
  constructor
  · intro hx
    refine cone_induction (P := fun x => x = 0 ∨ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      x = a • lik (1 / 3) + b • lik (2 / 3)) ?_ (Or.inl rfl) ?_ ?_ hx
    · rintro _ ⟨h, rfl⟩
      have h1 := lik_pos (q := 1 / 3) (by norm_num) (by norm_num) h
      have h2 := lik_pos (q := 2 / 3) (by norm_num) (by norm_num) h
      exact Or.inr ⟨_, _, by positivity, by positivity, coin_row h⟩
    · rintro x y (rfl | ⟨a, b, ha, hb, rfl⟩) (rfl | ⟨c, d, hc, hd, rfl⟩)
      · left; simp
      · right; exact ⟨c, d, hc, hd, by simp⟩
      · right; exact ⟨a, b, ha, hb, by simp⟩
      · right; exact ⟨a + c, b + d, by positivity, by positivity, by module⟩
    · rintro c x hc (rfl | ⟨a, b, ha, hb, rfl⟩)
      · left; simp
      · rcases hc.eq_or_lt with rfl | hc
        · left; simp
        · right; exact ⟨c * a, c * b, by positivity, by positivity, by module⟩
  · rintro (rfl | ⟨a, b, ha, hb, rfl⟩)
    · exact coinMix.C.zero_mem
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min (div_pos ha hb) (div_pos hb ha))
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hk1 := hk.trans_le (min_le_left _ _)
      have hk2 := hk.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hb] at hk1
      rw [lt_div_iff₀ ha] at hk2
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [pow_zero, one_mul] at hk1 hk2; linarith
      have hhalf : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hkpos.ne'
      have hx : (2 / 3 : ℝ) ^ k > 0 := by positivity
      have hy : (1 / 3 : ℝ) ^ k = (1 / 2) ^ k * (2 / 3) ^ k := by rw [← mul_pow]; norm_num
      set z : ℝ := (1 / 2) ^ k with hz
      set X : ℝ := (2 / 3) ^ k with hX
      have hz0 : 0 < z := by positivity
      have hD : 0 < 1 - z ^ 2 := by nlinarith
      have r0 := coin_row (List.replicate k ((), false))
      have r1 := coin_row (List.replicate k ((), true))
      have l1 : lik (1 / 3) (List.replicate k ((), false)) = X := by simp [lik, hX]; norm_num
      have l2 : lik (2 / 3) (List.replicate k ((), false)) = z * X := by
        simp only [lik, List.map_replicate, List.prod_replicate, Bool.false_eq_true, if_false]
        rw [← hy]; norm_num
      have l3 : lik (1 / 3) (List.replicate k ((), true)) = z * X := by
        simp only [lik, List.map_replicate, List.prod_replicate, if_true]
        rw [← hy]
      have l4 : lik (2 / 3) (List.replicate k ((), true)) = X := by simp [lik, hX]
      rw [l1, l2] at r0
      rw [l3, l4] at r1
      have : a • lik (1 / 3) + b • lik (2 / 3) =
          (2 * (a - z * b) / (X * (1 - z ^ 2))) • coinMix.row (List.replicate k ((), false)) +
          (2 * (b - z * a) / (X * (1 - z ^ 2))) • coinMix.row (List.replicate k ((), true)) := by
        rw [r0, r1]
        funext v
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact coinMix.C.add_mem
        (cone_smul _ (div_nonneg (by linarith) (by positivity)) (coinMix.row_mem _))
        (cone_smul _ (div_nonneg (by linarith) (by positivity)) (coinMix.row_mem _))

theorem lik_nil (q : ℝ) : lik q [] = 1 := by simp [lik]

theorem proof_7_3 : claim_7_3 := by
  have hV : coinMix.V = Submodule.span ℝ {lik (1 / 3), lik (2 / 3)} := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, coin_row, Submodule.mem_span_pair]
      exact ⟨_, _, rfl⟩
    · refine Submodule.span_le.2 ?_
      have h1 : (1 : ℝ) • lik (1 / 3) + (1 : ℝ) • lik (2 / 3) ∈ coinMix.V :=
        coinMix.C_sub_V (coin_mem.2 (Or.inr ⟨1, 1, one_pos, one_pos, rfl⟩))
      have h2 : (2 : ℝ) • lik (1 / 3) + (1 : ℝ) • lik (2 / 3) ∈ coinMix.V :=
        coinMix.C_sub_V (coin_mem.2 (Or.inr ⟨2, 1, two_pos, one_pos, rfl⟩))
      have h3 : lik (1 / 3) ∈ coinMix.V := by
        have := coinMix.V.sub_mem h2 h1
        have e : (2 : ℝ) • lik (1 / 3) + (1 : ℝ) • lik (2 / 3) -
          ((1 : ℝ) • lik (1 / 3) + (1 : ℝ) • lik (2 / 3)) = lik (1 / 3) := by module
        rwa [e] at this
      have h4 : lik (2 / 3) ∈ coinMix.V := by
        have := coinMix.V.sub_mem h1 h3
        have e : (1 : ℝ) • lik (1 / 3) + (1 : ℝ) • lik (2 / 3) - lik (1 / 3) = lik (2 / 3) := by
          module
        rwa [e] at this
      rintro x (rfl | rfl)
      · exact h3
      · exact h4
  have hli : LinearIndependent ℝ ![lik (1 / 3), lik (2 / 3)] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact coin_li h
  have hr : Module.finrank ℝ coinMix.V = 2 := by
    have := finrank_span_eq_card hli
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at this
    rw [hV, this]; rfl
  have hbase : baseOf (coinMix.C : Set (List (Unit × Bool) → ℝ)) =
      openSegment ℝ (lik (1 / 3)) (lik (2 / 3)) := by
    ext x
    constructor
    · rintro ⟨hx, h1⟩
      rcases coin_mem.1 hx with rfl | ⟨a, b, ha, hb, rfl⟩
      · simp at h1
      · refine ⟨a, b, ha, hb, ?_, rfl⟩
        simpa [lik_nil] using h1
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨coin_mem.2 (Or.inr ⟨a, b, ha, hb, rfl⟩), by simpa [lik_nil] using hab⟩
  have h0 : lik (1 / 3) ∉ coinMix.C := by
    intro h
    rcases coin_mem.1 h with h | ⟨a, b, ha, hb, h⟩
    · have := congrFun h []; simp [lik_nil] at this
    · have : (a - 1) • lik (1 / 3) + b • lik (2 / 3) = 0 := by
        rw [sub_smul, one_smul, sub_add_eq_add_sub, ← h, sub_self]
      exact hb.ne' (coin_li this).2
  have h1 : lik (2 / 3) ∉ coinMix.C := by
    intro h
    rcases coin_mem.1 h with h | ⟨a, b, ha, hb, h⟩
    · have := congrFun h []; simp [lik_nil] at this
    · have : a • lik (1 / 3) + (b - 1) • lik (2 / 3) = 0 := by
        rw [sub_smul, one_smul, ← add_sub_assoc, ← h, sub_self]
      exact ha.ne' (coin_li this).1
  have hcl : lik (1 / 3) ∈ closure (baseOf (coinMix.C : Set (List (Unit × Bool) → ℝ))) := by
    rw [hbase, closure_openSegment]; exact left_mem_segment ℝ _ _
  refine ⟨coinMix, ?_, hr, coinMix.pointed, coinMix.generates, ?_, ?_, ?_, _, _, ?_, hbase, h0, h1⟩
  · exact Module.finite_of_finrank_pos (by rw [hr]; norm_num)
  · rintro x ⟨hx, hx1⟩ v
    have := coinMix.C_bound hx v
    rwa [hx1] at this
  · intro h
    exact h0 (closure_minimal
      (fun x (hx : x ∈ baseOf (coinMix.C : Set (List (Unit × Bool) → ℝ))) => hx.1) h hcl)
  · intro h
    exact h0 (h.isClosed.closure_eq ▸ hcl).1
  · intro h
    have : (1 : ℝ) • lik (1 / 3) + (-1 : ℝ) • lik (2 / 3) = 0 := by rw [h]; module
    exact one_ne_zero (coin_li this).1

/-! ### Adaptive policies -/

theorem policy_sum (M : Weights A E) (π : List E → A) : ∀ (n : ℕ) (past : List E)
    (h : List (A × E)), ∑ o : Fin n → E, M.w (h ++ policyWord π past (List.ofFn o)) = M.w h := by
  intro n
  induction n with
  | zero => intro past h; simp [policyWord]
  | succ n ih =>
    intro past h
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => E).sum_comp, Fintype.sum_prod_type,
      ← M.sum h (π past)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ih (past ++ [e]) (h ++ [(π past, e)])]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ, policyWord]

theorem proof_7_4 : claim_7_4 := by
  intro A E _ M n
  have h1 : ∀ π : List E → A, ∑ o : Fin n → E, M.w (policyWord π [] (List.ofFn o)) = 1 := by
    intro π
    have := policy_sum M π n [] []
    simpa [M.nil] using this
  refine ⟨h1, fun ι _ c π _ hc => ?_⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h1, mul_one, hc]

theorem exists_policy [Nonempty A] (h : List (A × E)) :
    ∃ (π : List E → A), policyWord π [] (h.map Prod.snd) = h := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let π : List E → A := fun p => (h[p.length]?.map Prod.fst).getD a₀
  refine ⟨π, ?_⟩
  have key : ∀ (u p' : List (A × E)) (p : List E), h = p' ++ u → p.length = p'.length →
      policyWord π p (u.map Prod.snd) = u := by
    intro u
    induction u with
    | nil => intro _ _ _ _; rfl
    | cons s u ih =>
      intro p' p hh hl
      have h1 : π p = s.1 := by
        simp only [π, hl]
        rw [hh]; simp
      simp only [List.map_cons, policyWord]
      rw [h1, ih (p' ++ [s]) (p ++ [s.2]) (by rw [hh]; simp) (by simp [hl])]
  exact key h [] [] rfl rfl

/-- The joint reachable vector after `h`. -/
def jointRow (M₁ M₂ : Weights A E) (h : List (A × E)) :
    (List (A × E) → ℝ) × (List (A × E) → ℝ) := (M₁.row h, M₂.row h)

/-- Span of the joint vectors after words of length at most `k`. -/
def jointSpan (M₁ M₂ : Weights A E) (k : ℕ) :
    Submodule ℝ ((List (A × E) → ℝ) × (List (A × E) → ℝ)) :=
  Submodule.span ℝ {z | ∃ h, h.length ≤ k ∧ z = jointRow M₁ M₂ h}

theorem joint_mono (M₁ M₂ : Weights A E) {j k : ℕ} (h : j ≤ k) :
    jointSpan M₁ M₂ j ≤ jointSpan M₁ M₂ k :=
  Submodule.span_mono fun _ ⟨g, hg, hz⟩ => ⟨g, hg.trans h, hz⟩

theorem joint_le (M₁ M₂ : Weights A E) (k : ℕ) : jointSpan M₁ M₂ k ≤ M₁.V.prod M₂.V := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, _, rfl⟩
  exact ⟨Submodule.subset_span ⟨h, rfl⟩, Submodule.subset_span ⟨h, rfl⟩⟩

theorem joint_stable (M₁ M₂ : Weights A E) {k : ℕ}
    (hk : jointSpan M₁ M₂ (k + 1) ≤ jointSpan M₁ M₂ k) (h : List (A × E)) :
    jointRow M₁ M₂ h ∈ jointSpan M₁ M₂ k := by
  induction h using List.reverseRecOn with
  | nil => exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | append_singleton h s ih =>
    have hS : jointSpan M₁ M₂ k ≤ (jointSpan M₁ M₂ k).comap ((shift s).prodMap (shift s)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      refine hk (Submodule.subset_span ⟨g ++ [s], by simpa using hg, ?_⟩)
      simp [jointRow, shift_row]
    have := hS ih
    simpa [jointRow, shift_row] using this

theorem finite_test (M₁ M₂ : Weights A E) [FiniteDimensional ℝ M₁.V] [FiniteDimensional ℝ M₂.V]
    (H : ∀ h : List (A × E),
      h.length ≤ Module.finrank ℝ M₁.V + Module.finrank ℝ M₂.V - 1 → M₁.w h = M₂.w h) :
    ∀ h, M₁.w h = M₂.w h := by
  set L := Module.finrank ℝ M₁.V + Module.finrank ℝ M₂.V - 1 with hL
  let eq : (M₁.V.prod M₂.V) ≃ₗ[ℝ] M₁.V × M₂.V :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfd : FiniteDimensional ℝ (M₁.V.prod M₂.V) := Module.Finite.equiv eq.symm
  have htot : Module.finrank ℝ (M₁.V.prod M₂.V) =
      Module.finrank ℝ M₁.V + Module.finrank ℝ M₂.V := by
    rw [eq.finrank_eq, Module.finrank_prod]
  have hfdk : ∀ k, FiniteDimensional ℝ (jointSpan M₁ M₂ k) := fun k =>
    Submodule.finiteDimensional_of_le (joint_le M₁ M₂ k)
  have dich : ∀ k, (∀ h, jointRow M₁ M₂ h ∈ jointSpan M₁ M₂ k) ∨
      k + 1 ≤ Module.finrank ℝ (jointSpan M₁ M₂ k) := by
    intro k
    induction k with
    | zero =>
      right
      rw [zero_add, Nat.one_le_iff_ne_zero]
      intro h0
      have h1 := Submodule.finrank_eq_zero.1 h0
      have h2 : jointRow M₁ M₂ [] ∈ jointSpan M₁ M₂ 0 :=
        Submodule.subset_span ⟨[], le_rfl, rfl⟩
      rw [h1, Submodule.mem_bot] at h2
      have h3 := congrFun (congrArg Prod.fst h2) []
      simp [jointRow, M₁.row_nil, M₁.nil] at h3
    | succ k ih =>
      rcases ih with h | h
      · exact Or.inl fun g => joint_mono M₁ M₂ (Nat.le_succ k) (h g)
      · by_cases hk : jointSpan M₁ M₂ (k + 1) ≤ jointSpan M₁ M₂ k
        · exact Or.inl fun g => joint_mono M₁ M₂ (Nat.le_succ k) (joint_stable M₁ M₂ hk g)
        · right
          have hlt : jointSpan M₁ M₂ k < jointSpan M₁ M₂ (k + 1) :=
            lt_of_le_not_ge (joint_mono M₁ M₂ (Nat.le_succ k)) hk
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  have hall : ∀ h, jointRow M₁ M₂ h ∈ jointSpan M₁ M₂ L := by
    rcases dich L with h | h
    · exact h
    · have heq : jointSpan M₁ M₂ L = M₁.V.prod M₂.V :=
        Submodule.eq_of_le_of_finrank_le (joint_le M₁ M₂ L) (by rw [htot]; omega)
      intro g
      rw [heq]
      exact ⟨Submodule.subset_span ⟨g, rfl⟩, Submodule.subset_span ⟨g, rfl⟩⟩
  let Δ : (List (A × E) → ℝ) × (List (A × E) → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj []).comp (LinearMap.fst ℝ _ _) - (LinearMap.proj []).comp (LinearMap.snd ℝ _ _)
  have hΔ : ∀ h, Δ (jointRow M₁ M₂ h) = M₁.w h - M₂.w h := by
    intro h
    show M₁.row h [] - M₂.row h [] = _
    rw [M₁.row_nil, M₂.row_nil]
  have hker : jointSpan M₁ M₂ L ≤ LinearMap.ker Δ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hΔ, H h hh, sub_self]
  intro h
  have := hker (hall h)
  rw [LinearMap.mem_ker, hΔ, sub_eq_zero] at this
  exact this

theorem opEquiv_iff_words [Nonempty A] (M₁ M₂ : Weights A E) :
    OpEquiv M₁ M₂ ↔ ∀ h, M₁.w h = M₂.w h := by
  constructor
  · rintro ⟨H, _⟩ h
    obtain ⟨π, hπ⟩ := exists_policy h
    have := H π (h.map Prod.snd)
    rwa [hπ] at this
  · intro H
    exact ⟨fun π o => H _, fun Ω _ μ _ π o => by simp only [H]⟩

theorem proof_7_5 : claim_7_5 := by
  intro A E _ _ M₁ M₂ _ _
  rw [opEquiv_iff_words]
  exact ⟨finite_test M₁ M₂, fun H h _ => H h⟩

/-- The one-dimensional model of Corollary 7.6: admitted letters act by one half, the letter that
is not admitted acts by `c`. -/
noncomputable def halfModel (c : ℝ) : LinModel ((Unit × Bool) ⊕ Unit) where
  V := ℝ
  T := Sum.elim (fun _ => (1 / 2 : ℝ) • LinearMap.id) fun _ => c • LinearMap.id
  v₀ := (1 : ℝ)
  u := LinearMap.id

/-- Its weights on admitted words. -/
noncomputable def halfWeights : Weights Unit Bool where
  w h := (1 / 2) ^ h.length
  nonneg h := by positivity
  nil := by simp
  sum h a := by simp [pow_succ]; ring

theorem half_word (c : ℝ) : ∀ (h : List (Unit × Bool)) (x : ℝ),
    wordMap (fun s => (halfModel c).T (Sum.inl s)) h x = (1 / 2 : ℝ) ^ h.length * x
  | [], x => by
    show x = (1 / 2 : ℝ) ^ 0 * x
    rw [pow_zero, one_mul]
  | s :: h, x => by
    have := half_word c h ((1 / 2 : ℝ) * x)
    show wordMap (fun s => (halfModel c).T (Sum.inl s)) h ((1 / 2 : ℝ) * x) = _
    rw [this]
    show (1 / 2 : ℝ) ^ h.length * ((1 / 2 : ℝ) * x) = (1 / 2 : ℝ) ^ (h.length + 1) * x
    ring

theorem half_fin : FiniteDimensional ℝ halfWeights.V := by
  have hle : halfWeights.V ≤ Submodule.span ℝ {halfWeights.row []} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨(1 / 2) ^ h.length, ?_⟩
    funext v
    simp only [Weights.row, halfWeights, Pi.smul_apply, smul_eq_mul, List.nil_append,
      List.length_append, pow_add]
  have : FiniteDimensional ℝ (Submodule.span ℝ {halfWeights.row []}) :=
    FiniteDimensional.span_singleton ℝ _
  exact Submodule.finiteDimensional_of_le hle

theorem proof_7_6 : claim_7_6 := by
  refine ⟨fun A E _ _ M₁ M₂ _ _ => (proof_7_5 A E M₁ M₂).symm, halfModel 1, halfModel 0,
    halfWeights, halfWeights, ?_, ?_, ?_, ?_, (opEquiv_iff_words _ _).2 fun _ => rfl, ?_⟩
  · intro h
    have := half_word 1 h 1
    rw [mul_one] at this
    exact this.symm
  · intro h
    have := half_word 0 h 1
    rw [mul_one] at this
    exact this.symm
  · exact half_fin
  · exact half_fin
  rintro ⟨Φ, h0, _, h2⟩
  have h3 : Φ ((1 : ℝ) • (1 : ℝ)) = (0 : ℝ) • Φ (1 : ℝ) := h2 (Sum.inr ()) (1 : ℝ)
  have h4 : Φ (1 : ℝ) = (1 : ℝ) := h0
  have h5 : (1 : ℝ) • (1 : ℝ) = (1 : ℝ) := one_smul _ _
  rw [h5, h4] at h3
  have h6 : (1 : ℝ) = (0 : ℝ) • (1 : ℝ) := h3
  norm_num at h6

end Nightfall.Realization
