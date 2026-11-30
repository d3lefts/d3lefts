import Expansion

/-!
# Norm bound by color separation (manuscript v2.1, §6, Eq. (8)–(9), Remark 8)

An abstract form of the norm estimate: if the logarithm coefficients vanish
outside an "active" family of supports of size at least three, and every
subfamily of active supports of size `u` gives operators of norm at most `A u`
on degree-at-most-`h` polynomials, then the canonical reduction has norm at
most `W_h = 1 + ∑_k (1/k!) ∑_{u_i ≥ 3, ∑ u_i ≤ h} k^{∑ u_i} ∏ A(u_i)`.
-/

namespace Nightfall.TC21
open Finset
open Nightfall.TensorCharacterV12.Wave6 (Coeff Degree Bounded ambientEval sign)
open Nightfall.TensorCharacterV12.Selector (selector monomial)
open Nightfall.TensorCharacterV21 (canonicalCoeffs expScalar tupleDisjoint colorOK
  colored_operator_identity)
set_option maxHeartbeats 20000000
noncomputable section
attribute [local instance 10] Classical.propDecidable

section Prod
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ordered product `S_0 ∘ S_1 ∘ ⋯ ∘ S_{k-1}` of cluster operators. -/
def prodOp (ell : Finset I → (I → Bool) → ℝ) :
    (k : ℕ) → (Fin k → Finset (Finset I)) → ((I → Bool) → ℝ) → (I → Bool) → ℝ
  | 0, _, f => f
  | k+1, T, f => clusterLin (T 0) ell (prodOp ell k (Fin.tail T) f)

theorem local_prod {k : ℕ} (ell : Finset I → (I → Bool) → ℝ)
    (hloc : ∀ U, Local (ell U) U) (W : Fin k → Finset I) :
    Local (fun y => ∏ i, ell (W i) y) ((univ : Finset (Fin k)).biUnion W) := by
  intro x y hxy
  apply Finset.prod_congr rfl
  intro i _
  exact hloc (W i) x y (fun a ha => hxy a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩))

theorem sel_zero (U : Finset I) (x : I → Bool) : sel U (fun _ => (0:ℝ)) x = 0 := by
  simp [sel]

theorem sel_sum_ite {k : ℕ} (U : Finset I) (P : (Fin k → Finset I) → Prop)
    [DecidablePred P] (F : (Fin k → Finset I) → (I → Bool) → ℝ) (x : I → Bool) :
    sel U (fun y => ∑ W, if P W then F W y else 0) x =
      ∑ W, if P W then sel U (F W) x else 0 := by
  rw [sel_sum U univ (fun W y => if P W then F W y else 0) x]
  apply Finset.sum_congr rfl
  intro W _
  by_cases hW : P W
  · simp only [if_pos hW]
  · simp only [if_neg hW]
    exact sel_zero U x

theorem sum_mem_ite {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (F : α → ℝ) :
    ∑ a ∈ s, F a = ∑ a, if a ∈ s then F a else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Expansion of an ordered product over pairwise disjoint support families. -/
theorem prodOp_expand (ell : Finset I → (I → Bool) → ℝ) (hloc : ∀ U, Local (ell U) U) :
    ∀ (k : ℕ) (T : Fin k → Finset (Finset I)),
    (∀ i j, i ≠ j → ∀ U ∈ T i, ∀ V ∈ T j, Disjoint U V) →
    ∀ (f : (I → Bool) → ℝ) (x : I → Bool),
    prodOp ell k T f x = ∑ W : Fin k → Finset I,
      if (∀ i, W i ∈ T i) then
        (∏ i, ell (W i) x) * sel ((univ : Finset (Fin k)).biUnion W) f x
      else 0
  | 0, T, _, f, x => by
    rw [Fintype.sum_unique]
    have hm : ∀ i : Fin 0, (default : Fin 0 → Finset I) i ∈ T i := fun i => Fin.elim0 i
    rw [if_pos hm]
    simp [prodOp, sel_empty]
  | k+1, T, hT, f, x => by
    have ih := prodOp_expand ell hloc k (Fin.tail T)
      (fun i j hij U hU V hV => hT i.succ j.succ
        (fun e => hij (Fin.succ_injective _ e)) U hU V hV) f
    have hg : prodOp ell k (Fin.tail T) f = fun y => ∑ W : Fin k → Finset I,
        if (∀ i, W i ∈ Fin.tail T i) then
          (∏ i, ell (W i) y) * sel ((univ : Finset (Fin k)).biUnion W) f y
        else 0 := funext ih
    have hstep : prodOp ell (k+1) T f x =
        ∑ U ∈ T 0, ell U x * sel U (prodOp ell k (Fin.tail T) f) x := rfl
    rw [hstep, sum_mem_ite (T 0), hg, sum_tuple_succ]
    apply Finset.sum_congr rfl
    intro U _
    by_cases hU : U ∈ T 0
    · rw [if_pos hU, sel_sum_ite U (fun W => ∀ i, W i ∈ Fin.tail T i)
        (fun W y => (∏ i, ell (W i) y) * sel ((univ : Finset (Fin k)).biUnion W) f y) x,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro W _
      have hiff : (∀ i, (Fin.cons U W : Fin (k+1) → Finset I) i ∈ T i) ↔
          (∀ i, W i ∈ Fin.tail T i) := by
        rw [Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
        exact ⟨fun h => h.2, fun h => ⟨hU, h⟩⟩
      by_cases hW : ∀ i, W i ∈ Fin.tail T i
      · rw [if_pos hW, if_pos (hiff.mpr hW)]
        beta_reduce
        have hd : Disjoint U ((univ : Finset (Fin k)).biUnion W) := by
          rw [Finset.disjoint_biUnion_right]
          intro i _
          exact hT 0 i.succ (Fin.succ_ne_zero i).symm U hU (W i) (hW i)
        rw [sel_mul_local U ((univ : Finset (Fin k)).biUnion W) hd
          (fun y => ∏ i, ell (W i) y)
          (fun y => sel ((univ : Finset (Fin k)).biUnion W) f y) (local_prod ell hloc W) x,
          sel_sel U _ hd, prod_cons (fun V => ell V x) U W, biUnion_cons U W]
        beta_reduce
        ring
      · rw [if_neg hW, if_neg (fun h => hW (hiff.mp h)), mul_zero]
    · rw [if_neg hU]
      symm
      apply Finset.sum_eq_zero
      intro W _
      rw [if_neg]
      intro h
      apply hU
      have := h 0
      simpa only [Fin.cons_zero] using this

/-- Successive application of operator bounds (each factor preserves degree). -/
theorem prodOp_bound (ell : Finset I → (I → Bool) → ℝ) (hloc : ∀ U, Local (ell U) U)
    (h : ℕ) :
    ∀ (k : ℕ) (T : Fin k → Finset (Finset I)) (A : Fin k → ℝ), (∀ i, 0 ≤ A i) →
    (∀ i, ∀ (g : (I → Bool) → ℝ) (M : ℝ), IsPoly g h → 0 ≤ M → (∀ y, |g y| ≤ M) →
      ∀ y, |clusterLin (T i) ell g y| ≤ A i * M) →
    ∀ (f : (I → Bool) → ℝ) (M : ℝ), IsPoly f h → 0 ≤ M → (∀ y, |f y| ≤ M) →
    IsPoly (prodOp ell k T f) h ∧ ∀ y, |prodOp ell k T f y| ≤ (∏ i, A i) * M
  | 0, T, A, _, _, f, M, hf, _, hb => ⟨hf, fun y => by simpa [prodOp] using hb y⟩
  | k+1, T, A, hA, hT, f, M, hf, hM, hb => by
    obtain ⟨hg1, hg2⟩ := prodOp_bound ell hloc h k (Fin.tail T) (fun i => A i.succ)
      (fun i => hA i.succ) (fun i => hT i.succ) f M hf hM hb
    have hP : 0 ≤ (∏ i : Fin k, A i.succ) * M :=
      mul_nonneg (Finset.prod_nonneg fun i _ => hA i.succ) hM
    refine ⟨clusterLin_isPoly (T 0) ell (fun U _ => hloc U) _ h hg1, fun y => ?_⟩
    have hb' := hT 0 _ _ hg1 hP hg2 y
    rw [Fin.prod_univ_succ]
    calc |prodOp ell (k+1) T f y| =
          |clusterLin (T 0) ell (prodOp ell k (Fin.tail T) f) y| := rfl
      _ ≤ A 0 * ((∏ i : Fin k, A i.succ) * M) := hb'
      _ = A 0 * (∏ i : Fin k, A i.succ) * M := by ring

end Prod

/-! ## The explicit constant -/

/-- Ordered size vectors `u_1, …, u_k ≥ 3` with `∑ u_i ≤ h`. -/
def sizeVecs (k h : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ => Finset.Icc 3 h).filter (fun u => ∑ i, u i ≤ h)

/-- The `k`-th block of (9): `∑_{u} k^{∑ u_i} ∏ A(u_i)`. -/
def blockTerm (h : ℕ) (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ u ∈ sizeVecs k h, (k:ℝ)^(∑ i, u i) * ∏ i, A (u i)

/-- The constant `W_h` of Eq. (9) for operator bounds `A`. -/
def Wabs (h : ℕ) (A : ℕ → ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 (h/3), (1 / (k.factorial : ℝ)) * blockTerm h A k

theorem sizeVecs_eq_empty (k h : ℕ) (hk : h/3 < k) : sizeVecs k h = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
  have hu1' := Fintype.mem_piFinset.mp hu1
  have hge : ∑ _i : Fin k, (3:ℕ) ≤ ∑ i, u i :=
    Finset.sum_le_sum (fun i _ => (Finset.mem_Icc.mp (hu1' i)).1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hge
  omega

theorem blockTerm_nonneg (h : ℕ) (A : ℕ → ℝ) (hA : ∀ u, 0 ≤ A u) (k : ℕ) :
    0 ≤ blockTerm h A k := by
  unfold blockTerm
  apply Finset.sum_nonneg
  intro u _
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hA (u i))

theorem Wabs_ge_one (h : ℕ) (A : ℕ → ℝ) (hA : ∀ u, 0 ≤ A u) : 1 ≤ Wabs h A := by
  unfold Wabs
  have : 0 ≤ ∑ k ∈ Finset.Icc 1 (h/3), (1 / (k.factorial : ℝ)) * blockTerm h A k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (blockTerm_nonneg h A hA k)
  linarith

section Main
variable {I : Type*} [Fintype I] [LinearOrder I]

theorem sel_poly_zero (c : Coeff I) (h : ℕ) (hc : Degree c h) (W : Finset I)
    (hW : h < W.card) (x : I → Bool) : sel W (fun y => ambientEval y c) x = 0 := by
  rw [sel_eval]
  have hz : selector W c = 0 := by
    funext S
    unfold selector
    split_ifs with hs
    · exact hc S (lt_of_lt_of_le hW (Finset.card_le_card hs))
    · rfl
  rw [hz, map_zero]

/-- The per-block estimate: the `k`-tuple part of Eq. (7) is bounded by the
`k`-th block of Eq. (9). -/
theorem tuple_block_bound {G : Type*} [AddCommGroup G] (p : I → G)
    (h : ℕ) (Act : Finset (Finset I)) (hAct3 : ∀ U ∈ Act, 3 ≤ U.card)
    (hvan : ∀ U, U ∉ Act → ∀ x, ellC p U x = 0)
    (A : ℕ → ℝ) (hA0 : ∀ u, 0 ≤ A u)
    (hAct : ∀ u, 3 ≤ u → u ≤ h → ∀ S ⊆ Act.filter (fun U => U.card = u),
      ∀ (g : (I → Bool) → ℝ) (M : ℝ), IsPoly g h → 0 ≤ M → (∀ y, |g y| ≤ M) →
        ∀ y, |clusterLin S (ellC p) g y| ≤ A u * M)
    (c : Coeff I) (hc : Degree c h) (M : ℝ) (hM : 0 ≤ M) (hb : Bounded c M)
    (x : I → Bool) (k : ℕ) (hk : 1 ≤ k) :
    |∑ V : Fin k → Finset I,
        (if tupleDisjoint V then
          (∏ i, ellC p (V i) x) *
            sel ((univ : Finset (Fin k)).biUnion V) (fun y => ambientEval y c) x
        else 0)| ≤ blockTerm h A k * M := by
  set f : (I → Bool) → ℝ := fun y => ambientEval y c with hfdef
  have hfpoly : IsPoly f h := ⟨c, hc, fun y => rfl⟩
  have hfb : ∀ y, |f y| ≤ M := hb
  let w : (Fin k → Finset I) → ℝ := fun V =>
    (∏ i, ellC p (V i) x) * sel ((univ : Finset (Fin k)).biUnion V) f x
  let τ : (Fin k → Finset I) → ℝ := fun V => if tupleDisjoint V then w V else 0
  change |∑ V, τ V| ≤ _
  let Good : Finset (Fin k → Finset I) :=
    univ.filter (fun V => (∀ i, V i ∈ Act) ∧ ∑ i, (V i).card ≤ h)
  -- Step 1: only active, total size ≤ h tuples contribute.
  have h1 : ∑ V, τ V = ∑ V ∈ Good, τ V := by
    symm
    apply Finset.sum_subset (Finset.subset_univ Good)
    intro V _ hV
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hV
    simp only [τ, w]
    split_ifs with hd
    · rcases hV with hV | hV
      · push_neg at hV
        obtain ⟨i, hi⟩ := hV
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hvan (V i) hi x), zero_mul]
      · have hcard : ((univ : Finset (Fin k)).biUnion V).card = ∑ i, (V i).card := by
          apply Finset.card_biUnion
          intro i _ j _ hij
          exact hd i j hij
        rw [sel_poly_zero c h hc _ (by omega) x, mul_zero]
    · rfl
  -- Step 2: group by size vectors.
  let σ : (Fin k → Finset I) → (Fin k → ℕ) := fun V i => (V i).card
  have hmaps : ∀ V ∈ Good, σ V ∈ sizeVecs k h := by
    intro V hV
    obtain ⟨hVa, hVh⟩ := (Finset.mem_filter.mp hV).2
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨hAct3 _ (hVa i), ?_⟩, hVh⟩
    exact le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le ((V j).card))
      (Finset.mem_univ i)) hVh
  have h2 : ∑ V ∈ Good, τ V = ∑ u ∈ sizeVecs k h, ∑ V ∈ Good.filter (fun V => σ V = u), τ V :=
    (Finset.sum_fiberwise_of_maps_to hmaps τ).symm
  rw [h1, h2]
  unfold blockTerm
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro u hu
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
  have hu1' : ∀ i, 3 ≤ u i ∧ u i ≤ h := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu1 i)
  -- Step 3: the fiber of `u` is the product family `T_u`.
  let Tu : Finset (Fin k → Finset I) :=
    univ.filter (fun V => ∀ i, V i ∈ Act.filter (fun U => U.card = u i))
  have h3 : Good.filter (fun V => σ V = u) = Tu := by
    ext V
    simp only [Good, Tu, σ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hVa, _⟩, hσ⟩ i
      exact ⟨hVa i, congrFun hσ i⟩
    · intro hV
      have hσ : (fun i => (V i).card) = u := funext fun i => (hV i).2
      refine ⟨⟨fun i => (hV i).1, ?_⟩, hσ⟩
      have : ∑ i, (V i).card = ∑ i, u i := Finset.sum_congr rfl fun i _ => (hV i).2
      omega
  rw [h3]
  -- Step 4: color separation and the product estimate.
  have hkpos : 0 < k := hk
  have hsize : ∀ V ∈ Tu, ∑ j, (V j).card = ∑ i, u i := by
    intro V hV
    exact Finset.sum_congr rfl fun i _ =>
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hV).2 i)).2
  have hco := colored_operator_identity k (∑ i, u i) hkpos Tu hsize w
  let Tc : (I → Fin k) → Fin k → Finset (Finset I) := fun col i =>
    (Act.filter (fun U => U.card = u i)).filter (fun U => ∀ a ∈ U, col a = i)
  have hdisc : ∀ col : I → Fin k, ∀ i j, i ≠ j → ∀ U ∈ Tc col i, ∀ V ∈ Tc col j,
      Disjoint U V := by
    intro col i j hij U hU V hV
    apply Finset.disjoint_left.mpr
    intro a haU haV
    have h1 := (Finset.mem_filter.mp hU).2 a haU
    have h2 := (Finset.mem_filter.mp hV).2 a haV
    exact hij (h1.symm.trans h2)
  have hcol : ∀ col : I → Fin k,
      (∑ V ∈ Tu, if colorOK k V col then w V else 0) = prodOp (ellC p) k (Tc col) f x := by
    intro col
    rw [prodOp_expand (ellC p) (ellC_local p) k (Tc col) (hdisc col) f x]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro V _
    have hiff : (∀ i, V i ∈ Tc col i) ↔
        (∀ i, V i ∈ Act.filter (fun U => U.card = u i)) ∧ colorOK k V col := by
      simp only [Tc, Finset.mem_filter, colorOK]
      constructor
      · intro hV
        exact ⟨fun i => (hV i).1, fun j a ha => (hV j).2 a ha⟩
      · rintro ⟨hV1, hV2⟩ i
        exact ⟨hV1 i, fun a ha => hV2 i a ha⟩
    by_cases hP : ∀ i, V i ∈ Act.filter (fun U => U.card = u i)
    · by_cases hC : colorOK k V col
      · rw [if_pos hP, if_pos hC, if_pos (hiff.mpr ⟨hP, hC⟩)]
      · rw [if_pos hP, if_neg hC, if_neg (fun h => hC (hiff.mp h).2)]
    · rw [if_neg hP, if_neg (fun h => hP (hiff.mp h).1)]
  have hbound : ∀ col : I → Fin k,
      |prodOp (ellC p) k (Tc col) f x| ≤ (∏ i, A (u i)) * M := by
    intro col
    have hT : ∀ i, ∀ (g : (I → Bool) → ℝ) (M' : ℝ), IsPoly g h → 0 ≤ M' →
        (∀ y, |g y| ≤ M') → ∀ y, |clusterLin (Tc col i) (ellC p) g y| ≤ A (u i) * M' := by
      intro i g M' hg hM' hgb y
      exact hAct (u i) (hu1' i).1 (hu1' i).2 (Tc col i) (Finset.filter_subset _ _)
        g M' hg hM' hgb y
    exact (prodOp_bound (ellC p) (ellC_local p) h k (Tc col) (fun i => A (u i))
      (fun i => hA0 (u i)) hT f M hfpoly hM hfb).2 x
  have hτ : ∑ V ∈ Tu, τ V = ∑ V ∈ Tu, if tupleDisjoint V then w V else 0 := rfl
  rw [hτ, hco]
  simp_rw [hcol]
  have hN : (0:ℝ) < (k:ℝ)^Fintype.card I := by positivity
  have havg : |(∑ col : I → Fin k, prodOp (ellC p) k (Tc col) f x) / (k:ℝ)^Fintype.card I|
      ≤ (∏ i, A (u i)) * M := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc
      |∑ col : I → Fin k, prodOp (ellC p) k (Tc col) f x|
          ≤ ∑ col : I → Fin k, |prodOp (ellC p) k (Tc col) f x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _col : I → Fin k, (∏ i, A (u i)) * M := Finset.sum_le_sum fun col _ => hbound col
      _ = (∏ i, A (u i)) * M * (k:ℝ)^Fintype.card I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)^(∑ i, u i))]
  calc
    (k:ℝ)^(∑ i, u i) *
        |(∑ col : I → Fin k, prodOp (ellC p) k (Tc col) f x) / (k:ℝ)^Fintype.card I|
        ≤ (k:ℝ)^(∑ i, u i) * ((∏ i, A (u i)) * M) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (k:ℝ)^(∑ i, u i) * (∏ i, A (u i)) * M := by ring

/-- Abstract form of Theorem 1's norm bound (and of Remark 8). -/
theorem abstract_norm_bound {G : Type*} [AddCommGroup G] (p : I → G)
    (h : ℕ) (Act : Finset (Finset I)) (hAct3 : ∀ U ∈ Act, 3 ≤ U.card)
    (hvan : ∀ U, U ∉ Act → ∀ x, ellC p U x = 0)
    (A : ℕ → ℝ) (hA0 : ∀ u, 0 ≤ A u)
    (hAct : ∀ u, 3 ≤ u → u ≤ h → ∀ S ⊆ Act.filter (fun U => U.card = u),
      ∀ (g : (I → Bool) → ℝ) (M : ℝ), IsPoly g h → 0 ≤ M → (∀ y, |g y| ≤ M) →
        ∀ y, |clusterLin S (ellC p) g y| ≤ A u * M)
    (c : Coeff I) (hc : Degree c h) (M : ℝ) (hM : 0 ≤ M) (hb : Bounded c M)
    (x : I → Bool) :
    |ambientEval x (canonicalCoeffs p c)| ≤ Wabs h A * M := by
  rw [canonical_expansion]
  set S : ℕ → ℝ := fun k => ∑ V : Fin k → Finset I,
    (if tupleDisjoint V then
      (∏ i, ellC p (V i) x) *
        sel ((univ : Finset (Fin k)).biUnion V) (fun y => ambientEval y c) x
    else 0) with hS
  have hS0 : S 0 = ambientEval x c := by
    simp only [hS]
    rw [Fintype.sum_unique]
    have hd : tupleDisjoint (default : Fin 0 → Finset I) := fun j => Fin.elim0 j
    rw [if_pos hd]
    simp [sel_empty]
  have hSk : ∀ k, 1 ≤ k → |S k| ≤ blockTerm h A k * M := fun k hk =>
    tuple_block_bound p h Act hAct3 hvan A hA0 hAct c hc M hM hb x k hk
  let φ : ℕ → ℝ := fun k => (1 / (k.factorial : ℝ)) * blockTerm h A k
  have hφ0 : ∀ k, 0 ≤ φ k := fun k => mul_nonneg (by positivity) (blockTerm_nonneg h A hA0 k)
  have hφz : ∀ k, h/3 < k → φ k = 0 := by
    intro k hk
    simp only [φ, blockTerm, sizeVecs_eq_empty k h hk, Finset.sum_empty, mul_zero]
  have hexp : ∀ k, expScalar k = 1 / (k.factorial : ℝ) := fun k => rfl
  calc
    |∑ k ∈ range (Fintype.card I + 1), expScalar k * S k|
        ≤ ∑ k ∈ range (Fintype.card I + 1), |expScalar k * S k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ range (Fintype.card I), |expScalar (k+1) * S (k+1)| + |expScalar 0 * S 0| :=
      Finset.sum_range_succ' _ _
    _ ≤ ∑ k ∈ range (Fintype.card I), φ (k+1) * M + M := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, hexp, abs_of_nonneg (by positivity)]
        calc
          1 / ((k+1).factorial : ℝ) * |S (k+1)|
              ≤ 1 / ((k+1).factorial : ℝ) * (blockTerm h A (k+1) * M) :=
            mul_le_mul_of_nonneg_left (hSk (k+1) (by omega)) (by positivity)
          _ = φ (k+1) * M := by simp only [φ]; ring
      · rw [hS0, hexp, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
        exact hb x
    _ ≤ (∑ k ∈ Finset.Icc 1 (h/3), φ k) * M + M := by
      apply add_le_add_left
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      have hshift : ∑ k ∈ range (Fintype.card I), φ (k+1) =
          ∑ k ∈ Finset.Ico 1 (Fintype.card I + 1), φ k := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr (by simp)
        intro k _
        rw [add_comm]
      rw [hshift]
      have hsplit : ∑ k ∈ Finset.Ico 1 (Fintype.card I + 1), φ k =
          ∑ k ∈ (Finset.Ico 1 (Fintype.card I + 1)).filter (fun k => k ≤ h/3), φ k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k hk hk'
        simp only [Finset.mem_filter, hk, true_and, not_le] at hk'
        exact hφz k hk'
      rw [hsplit]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk1).1, hk2⟩
      · intro k _ _
        exact hφ0 k
    _ = Wabs h A * M := by
      unfold Wabs
      ring

end Main
end
end Nightfall.TC21
