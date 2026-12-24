import RCThreshold
import Mathlib

/-! # Second-order defects: the [[4,2,2]] code and an unbounded gap -/

open scoped TensorProduct
open Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.RealCond

section Two

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- `x ⊗ y`. -/
noncomputable def tm2 (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x y : V) :
    ⨂[K] _ : Fin 2, V :=
  PiTensorProduct.tprod K ![x, y]

theorem tpow_two (x : V) : tpow K 2 x = tm2 K x x := by
  unfold tpow tm2
  congr 1
  funext i
  fin_cases i <;> rfl

theorem update_left (x y z : V) : Function.update ![x, y] 0 z = ![z, y] := by
  funext i
  fin_cases i <;> simp

theorem update_right (x y z : V) : Function.update ![x, y] 1 z = ![x, z] := by
  funext i
  fin_cases i <;> simp

theorem tm2_add_left (x x' y : V) : tm2 K (x + x') y = tm2 K x y + tm2 K x' y := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin 2 => V)).map_update_add ![x, y] 0 x x'
  rw [update_left, update_left, update_left] at h
  exact h

theorem tm2_add_right (x y y' : V) : tm2 K x (y + y') = tm2 K x y + tm2 K x y' := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin 2 => V)).map_update_add ![x, y] 1 y y'
  rw [update_right, update_right, update_right] at h
  exact h

theorem tm2_smul_left (c : K) (x y : V) : tm2 K (c • x) y = c • tm2 K x y := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin 2 => V)).map_update_smul ![x, y] 0 c x
  rw [update_left, update_left] at h
  exact h

theorem tm2_smul_right (c : K) (x y : V) : tm2 K x (c • y) = c • tm2 K x y := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin 2 => V)).map_update_smul ![x, y] 1 c y
  rw [update_right, update_right] at h
  exact h

theorem tpow_two_neg (x : V) : tpow K 2 (-x) = tpow K 2 x := by
  rw [← neg_one_smul K x, tpow_two, tpow_two, tm2_smul_left, tm2_smul_right, smul_smul]
  norm_num

/-- The symmetric product `x ⊗ y + y ⊗ x`. -/
noncomputable def sym2 (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] (x y : V) :
    ⨂[K] _ : Fin 2, V :=
  tm2 K x y + tm2 K y x

theorem tpow_two_add (x y : V) :
    tpow K 2 (x + y) = tpow K 2 x + tpow K 2 y + sym2 K x y := by
  simp only [tpow_two, sym2, tm2_add_left, tm2_add_right]
  abel

theorem sym2_add (x y y' : V) : sym2 K x (y + y') = sym2 K x y + sym2 K x y' := by
  simp only [sym2, tm2_add_left, tm2_add_right]
  abel

theorem sym2_smul (c : K) (x y : V) : sym2 K x (c • y) = c • sym2 K x y := by
  simp only [sym2, tm2_smul_left, tm2_smul_right, smul_add]

theorem sym2_smul_left (c : K) (x y : V) : sym2 K (c • x) y = c • sym2 K x y := by
  simp only [sym2, tm2_smul_left, tm2_smul_right, smul_add]

theorem sym2_comm (x y : V) : sym2 K x y = sym2 K y x := add_comm _ _

theorem tpow_two_ne_zero {x : V} (hx : x ≠ 0) : tpow K 2 x ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m : Module.Dual K V, m x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx ((Module.forall_dual_apply_eq_zero_iff K x).mp hall)
  have h1 := prodFunctional_tpow 2 m x
  rw [h, map_zero] at h1
  exact hm (pow_eq_zero_iff two_ne_zero |>.mp h1.symm)

/-- If a subspace of tensors contains the squares of the `u_i` and of the `u_i + u_j`, it
contains the square of every combination of the `u_i`. -/
theorem square_mem {q : ℕ} (M : Submodule K (⨂[K] _ : Fin 2, V)) (u : Fin q → V)
    (h1 : ∀ i, tpow K 2 (u i) ∈ M) (h2 : ∀ i j, i < j → tpow K 2 (u i + u j) ∈ M)
    (c : Fin q → K) : tpow K 2 (∑ i, c i • u i) ∈ M := by
  classical
  have hlt : ∀ i j, i < j → sym2 K (u i) (u j) ∈ M := by
    intro i j hij
    have h := h2 i j hij
    rw [tpow_two_add] at h
    exact (Submodule.add_mem_iff_right M (M.add_mem (h1 i) (h1 j))).mp h
  have hs : ∀ i j, sym2 K (u i) (u j) ∈ M := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact hlt i j h
    · subst h
      have : sym2 K (u i) (u i) = tpow K 2 (u i) + tpow K 2 (u i) := by
        rw [tpow_two]
        rfl
      rw [this]
      exact M.add_mem (h1 i) (h1 i)
    · rw [sym2_comm]
      exact hlt j i h
  have hz : tpow K 2 (0 : V) = 0 := by
    have h := tm2_smul_left (0 : K) (0 : V) (0 : V)
    rwa [zero_smul, zero_smul, ← tpow_two] at h
  have hB : ∀ (s : Finset (Fin q)) (a : Fin q), sym2 K (u a) (∑ i ∈ s, c i • u i) ∈ M := by
    intro s a
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      have h := sym2_smul (0 : K) (u a) (0 : V)
      rw [zero_smul, zero_smul] at h
      rw [h]
      exact M.zero_mem
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, sym2_add, sym2_smul]
      exact M.add_mem (M.smul_mem _ (hs a b)) ih
  have hall : ∀ s : Finset (Fin q), tpow K 2 (∑ i ∈ s, c i • u i) ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hz]
      exact M.zero_mem
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, tpow_two_add, sym2_smul_left]
      refine M.add_mem (M.add_mem ?_ ih) (M.smul_mem _ (hB s b))
      rw [tpow_two, tm2_smul_left, tm2_smul_right, ← tpow_two]
      exact M.smul_mem _ (M.smul_mem _ (h1 b))
  exact hall Finset.univ

end Two

section Common

variable {K : Type} [Field K] [DecidableEq K] [Infinite K] {σ ι : Type} [Fintype σ]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem siteVec_sq_mem (Φ : (σ → K) →ₗ[K] (ι → K)) (W : Submodule K (σ → K)) (i : ι) :
    tpow K 2 (siteVec Φ W i) ∈ moments 2 (localSet K (siteVec Φ W) 2) := by
  refine Submodule.subset_span ⟨_, Set.mem_iUnion.mpr ⟨⟨{i}, by simp⟩, ?_⟩, rfl⟩
  exact Submodule.subset_span ⟨i, by simp, rfl⟩

/-- A nonzero common second moment forces `τ = 1` when `d_rel ≥ 1`. -/
theorem tau_eq_one {Φ : (σ → K) →ₗ[K] (ι → K)} (hΦ : Function.Injective Φ)
    {W : Submodule K (σ → K)} (hW : W ≠ ⊤) (h : commonMoments Φ W 2 ≠ ⊥) : tau Φ W = 1 := by
  apply le_antisymm
  · by_contra hlt
    exact h ((certIdeal_eq_pow_iff hΦ W 2).mp ((le_tau_iff Φ hW 2).mp (by omega) 2 (le_refl 2)))
  · rw [le_tau_iff Φ hW]
    intro s hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
    · exact saturated_zero Φ W
    · rw [pow_one]
      exact Calculus.obstruction_one _ (aeval_coordForm_surjective hΦ) _

end Common

section FourTwoTwo

variable (K : Type) [Field K]

/-- The [4,3,2] even-weight code with generators 1111, 1100, 0110. -/
def evenCode : (Fin 3 → K) →ₗ[K] (Fin 4 → K) where
  toFun a := ![a 0 + a 1, a 0 + a 1 + a 2, a 0 + a 2, a 0]
  map_add' a b := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c a := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The message subspace encoding the span of 1111. -/
def evenSpace : Submodule K (Fin 3 → K) where
  carrier := {a | a 1 = 0 ∧ a 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Pi.add_apply, h1, h3, add_zero], by rw [Pi.add_apply, h2, h4, add_zero]⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by rw [Pi.smul_apply, h1, smul_zero], by rw [Pi.smul_apply, h2, smul_zero]⟩

theorem evenCode_apply (a : Fin 3 → K) :
    evenCode K a = ![a 0 + a 1, a 0 + a 1 + a 2, a 0 + a 2, a 0] := rfl

theorem evenCode_injective : Function.Injective (evenCode K) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  rw [evenCode_apply] at h
  have h0 : a 0 + a 1 = 0 := congrFun h 0
  have h2 : a 0 + a 2 = 0 := congrFun h 2
  have h3 : a 0 = 0 := congrFun h 3
  rw [h3, zero_add] at h0 h2
  funext i
  fin_cases i
  · exact h3
  · exact h0
  · exact h2

theorem evenSpace_ne_top : evenSpace K ≠ ⊤ := by
  intro h
  have : (![0, 1, 0] : Fin 3 → K) ∈ evenSpace K := by
    rw [h]
    exact Submodule.mem_top
  exact one_ne_zero (α := K) this.1

variable [DecidableEq K]

theorem evenCode_dRel : dRel (evenCode K) (evenSpace K) = 2 := by
  apply le_antisymm
  · have h : (![0, 1, 0] : Fin 3 → K) ∉ evenSpace K := fun h => one_ne_zero (α := K) h.1
    refine (dRel_le (Φ := evenCode K) h).trans (weight_le_iff.mpr ⟨{0, 1}, by simp, ?_⟩)
    intro i hi
    rw [evenCode_apply]
    fin_cases i <;> simp at hi ⊢
  · obtain ⟨x, hx, hw⟩ := exists_dRel (evenCode K) (evenSpace_ne_top K)
    by_contra hlt
    obtain ⟨S, hS, hz⟩ := weight_le_iff.mp (show weight (evenCode K x) ≤ 1 by omega)
    obtain ⟨j, hj⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
    have hoff : ∀ i, i ≠ j → evenCode K x i = 0 := fun i hi =>
      hz i fun h => hi (Finset.mem_singleton.mp (hj h))
    rw [evenCode_apply] at hoff
    apply hx
    have e0 : j ≠ 0 → x 0 + x 1 = 0 := fun h => hoff 0 (Ne.symm h)
    have e1 : j ≠ 1 → x 0 + x 1 + x 2 = 0 := fun h => hoff 1 (Ne.symm h)
    have e2 : j ≠ 2 → x 0 + x 2 = 0 := fun h => hoff 2 (Ne.symm h)
    have e3 : j ≠ 3 → x 0 = 0 := fun h => hoff 3 (Ne.symm h)
    fin_cases j
    · have a1 := e1 (by decide)
      have a2 := e2 (by decide)
      have a3 := e3 (by decide)
      exact ⟨(by linear_combination a1 - a2), (by linear_combination a2 - a3)⟩
    · have a0 := e0 (by decide)
      have a2 := e2 (by decide)
      have a3 := e3 (by decide)
      exact ⟨(by linear_combination a0 - a3), (by linear_combination a2 - a3)⟩
    · have a0 := e0 (by decide)
      have a1 := e1 (by decide)
      have a3 := e3 (by decide)
      exact ⟨(by linear_combination a0 - a3), (by linear_combination a1 - a0)⟩
    · have a0 := e0 (by decide)
      have a1 := e1 (by decide)
      have a2 := e2 (by decide)
      exact ⟨(by linear_combination a1 - a2), (by linear_combination a1 - a0)⟩

omit [DecidableEq K] in
theorem sub_sub_mem {E : Type} [AddCommGroup E] [Module K E] {P : Submodule K E} {a b c : E}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) : a - b - c ∈ P :=
  P.sub_mem (P.sub_mem ha hb) hc

omit [DecidableEq K] in
theorem sub_add_sub_mem {E : Type} [AddCommGroup E] [Module K E] {P : Submodule K E}
    {a b c d : E} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) : a - b + c - d ∈ P :=
  P.sub_mem (P.add_mem (P.sub_mem ha hb) hc) hd

theorem even_identity {V : Type} [AddCommGroup V] [Module K V] (a b c : V) :
    tpow K 2 ((a + b) + (b + c)) - tpow K 2 (a + b) - tpow K 2 (b + c) =
      tpow K 2 (-(a + b + c)) - tpow K 2 a + tpow K 2 b - tpow K 2 c := by
  rw [tpow_two_neg]
  simp only [tpow_two, tm2_add_left, tm2_add_right]
  abel

variable [Infinite K]

theorem evenCode_common : commonMoments (evenCode K) (evenSpace K) 2 ≠ ⊥ := by
  set Φ := evenCode K
  set W := evenSpace K
  set v := siteVec Φ W
  have hadd : ∀ i j, v i + v j = (wordSpace Φ W).mkQ (Pi.single i 1 + Pi.single j 1) :=
    fun i j => (map_add _ _ _).symm
  have hy : redMap Φ W ![0, 1, 0] = v 0 + v 1 := by
    rw [hadd]
    show (wordSpace Φ W).mkQ (evenCode K ![0, 1, 0]) = _
    congr 1
    rw [evenCode_apply]
    funext i
    fin_cases i <;> simp
  have hz : redMap Φ W ![0, 0, 1] = v 1 + v 2 := by
    rw [hadd]
    show (wordSpace Φ W).mkQ (evenCode K ![0, 0, 1]) = _
    congr 1
    rw [evenCode_apply]
    funext i
    fin_cases i <;> simp
  have hx : redMap Φ W ![0, 1, 1] = (v 0 + v 1) + (v 1 + v 2) := by
    rw [← hy, ← hz, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp
  have h4 : v 3 = -(v 0 + v 1 + v 2) := by
    rw [eq_neg_iff_add_eq_zero]
    show (wordSpace Φ W).mkQ (Pi.single 3 1) + ((wordSpace Φ W).mkQ (Pi.single 0 1) +
      (wordSpace Φ W).mkQ (Pi.single 1 1) + (wordSpace Φ W).mkQ (Pi.single 2 1)) = 0
    rw [← map_add, ← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨![1, 0, 0], ⟨rfl, rfl⟩, ?_⟩
    show evenCode K ![1, 0, 0] = _
    rw [evenCode_apply]
    funext i
    fin_cases i <;> simp
  have hid := even_identity K (v 0) (v 1) (v 2)
  rw [← h4, ← hx, ← hy, ← hz] at hid
  set t := tpow K 2 (redMap Φ W ![0, 1, 1]) - tpow K 2 (redMap Φ W ![0, 1, 0]) -
    tpow K 2 (redMap Φ W ![0, 0, 1]) with ht
  have hD : ∀ x, tpow K 2 (redMap Φ W x) ∈ moments 2 (codeQuot Φ W : Set (QuotSpace Φ W)) :=
    fun x => Submodule.subset_span ⟨_, ⟨x, rfl⟩, rfl⟩
  have h1 : t ∈ moments 2 (codeQuot Φ W : Set (QuotSpace Φ W)) := by
    rw [ht]
    exact @sub_sub_mem K _ (⨂[K] _ : Fin 2, QuotSpace Φ W) _ _ _ _ _ _ (hD _) (hD _) (hD _)
  have hS := siteVec_sq_mem Φ W
  have h2 : t ∈ moments 2 (localSet K (siteVec Φ W) 2) := by
    rw [hid]
    exact @sub_add_sub_mem K _ (⨂[K] _ : Fin 2, QuotSpace Φ W) _ _ _ _ _ _ _ (hS 3) (hS 0) (hS 1)
      (hS 2)
  intro hbot
  have h0 : t = 0 := by
    have : t ∈ commonMoments Φ W 2 := ⟨h1, h2⟩
    rwa [hbot, Submodule.mem_bot] at this
  have hkill : ∀ i j : Fin 4, i ≠ j → wordSpace Φ W ≤
      LinearMap.ker ((LinearMap.proj i : (Fin 4 → K) →ₗ[K] K) - LinearMap.proj j) := by
    rintro i j _ _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.proj_apply]
    show evenCode K w i - evenCode K w j = 0
    rw [evenCode_apply, hw.1, hw.2]
    fin_cases i <;> fin_cases j <;> simp
  let β := (wordSpace Φ W).liftQ _ (hkill 0 3 (by decide))
  let γ := (wordSpace Φ W).liftQ _ (hkill 2 3 (by decide))
  have hβ : ∀ x, β (redMap Φ W x) = x 1 := by
    intro x
    show evenCode K x 0 - evenCode K x 3 = x 1
    rw [evenCode_apply]
    simp
  have hγ : ∀ x, γ (redMap Φ W x) = x 2 := by
    intro x
    show evenCode K x 2 - evenCode K x 3 = x 2
    rw [evenCode_apply]
    simp
  have hg : ∀ x, prodFunctional 2 ![β, γ] (tpow K 2 (redMap Φ W x)) = x 1 * x 2 := by
    intro x
    unfold tpow
    rw [prodFunctional_tprod, Fin.prod_univ_two]
    show β _ * γ _ = _
    rw [hβ, hγ]
  have h3 := congrArg (prodFunctional 2 ![β, γ]) h0
  rw [ht, map_sub, map_sub, hg, hg, hg, map_zero] at h3
  simp at h3

/-- **Example 4.6.** Over every infinite field, `d_rel = 2` and `τ = 1`. -/
theorem even_example : dRel (evenCode K) (evenSpace K) = 2 ∧ tau (evenCode K) (evenSpace K) = 1 :=
  ⟨evenCode_dRel K, tau_eq_one (evenCode_injective K) (evenSpace_ne_top K) (evenCode_common K)⟩

end FourTwoTwo

section Gap

variable {K : Type} [Field K] {q : ℕ}

/-- The pairs `i < j`. -/
abbrev Pairs (q : ℕ) : Type := {p : Fin q × Fin q // p.1 < p.2}

/-- Site vectors: all `e_i` and all `e_i + e_j`. -/
def gapVec (K : Type) [Field K] (q : ℕ) : Fin q ⊕ Pairs q → (Fin q → K) :=
  Sum.elim (fun i => Pi.single i 1) fun p => Pi.single p.1.1 1 + Pi.single p.1.2 1

/-- The code realizing the configuration `(gapVec, K δ)`. -/
def gapCode (δ : Fin q → K) : (Option (Pairs q) → K) →ₗ[K] (Fin q ⊕ Pairs q → K) where
  toFun a := Sum.elim (fun i => a none * δ i - ∑ p : Pairs q, a (some p) * gapVec K q (Sum.inr p) i)
    fun p => a (some p)
  map_add' a b := by
    funext s
    cases s with
    | inl i =>
      simp only [Sum.elim_inl, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    | inr p => rfl
  map_smul' c a := by
    funext s
    cases s with
    | inl i =>
      simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
        Finset.mul_sum, mul_assoc]
    | inr p => rfl

/-- The messages with vanishing first coordinate. -/
def gapSpace (K : Type) [Field K] (q : ℕ) : Submodule K (Option (Pairs q) → K) :=
  LinearMap.ker (LinearMap.proj none)

/-- `δ` lies outside every span of fewer than `q` sites. -/
def Generic (δ : Fin q → K) : Prop :=
  ∀ S : Finset (Fin q ⊕ Pairs q), S.card < q → δ ∉ Submodule.span K (gapVec K q '' (S : Set _))

theorem mem_gapSpace {a : Option (Pairs q) → K} : a ∈ gapSpace K q ↔ a none = 0 := Iff.rfl

theorem gap_syndrome (δ : Fin q → K) (a : Option (Pairs q) → K) :
    ∑ s, gapCode δ a s • gapVec K q s = a none • δ := by
  rw [Fintype.sum_sum_type]
  funext i
  have h1 : (∑ j : Fin q, gapCode δ a (Sum.inl j) • gapVec K q (Sum.inl j)) i =
      gapCode δ a (Sum.inl i) := by
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [gapVec]
    · intro j _ hj
      simp [gapVec, Ne.symm hj]
    · simp
  have h2 : (∑ p : Pairs q, gapCode δ a (Sum.inr p) • gapVec K q (Sum.inr p)) i =
      ∑ p : Pairs q, a (some p) * gapVec K q (Sum.inr p) i := by
    rw [Finset.sum_apply]
    rfl
  rw [Pi.add_apply, h1, h2]
  show a none * δ i - _ + _ = a none * δ i
  ring

theorem gap_ne_zero {δ : Fin q → K} (hq : 1 ≤ q) (hδ : Generic δ) : δ ≠ 0 := by
  rintro rfl
  exact hδ ∅ (by rw [Finset.card_empty]; omega) (Submodule.zero_mem _)

theorem gapCode_injective {δ : Fin q → K} (hq : 1 ≤ q) (hδ : Generic δ) :
    Function.Injective (gapCode δ) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  have h1 := gap_syndrome δ a
  rw [h] at h1
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h1
  have h2 : a none = 0 := (smul_eq_zero.mp h1.symm).resolve_right (gap_ne_zero hq hδ)
  funext o
  cases o with
  | none => exact h2
  | some p => exact congrFun h (Sum.inr p)

theorem gapSpace_ne_top (K : Type) [Field K] (q : ℕ) : gapSpace K q ≠ ⊤ := by
  intro h
  have : (fun _ => 1 : Option (Pairs q) → K) ∈ gapSpace K q := by
    rw [h]
    exact Submodule.mem_top
  exact one_ne_zero (α := K) (mem_gapSpace.mp this)

/-- The message `(1, 0)`. -/
def gapMsg (K : Type) [Field K] (q : ℕ) : Option (Pairs q) → K := fun o => o.elim 1 fun _ => 0

theorem gapCode_msg (δ : Fin q → K) : gapCode δ (gapMsg K q) = Sum.elim δ fun _ => 0 := by
  funext s
  cases s with
  | inl i =>
    show (1 : K) * δ i - ∑ p : Pairs q, (0 : K) * _ = δ i
    simp
  | inr p => rfl

variable [DecidableEq K]

theorem gapCode_dRel {δ : Fin q → K} (hδ : Generic δ) : dRel (gapCode δ) (gapSpace K q) = q := by
  classical
  apply le_antisymm
  · have h : gapMsg K q ∉ gapSpace K q := fun h => one_ne_zero (α := K) (mem_gapSpace.mp h)
    refine (dRel_le (Φ := gapCode δ) h).trans (weight_le_iff.mpr
      ⟨Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩, by simp, ?_⟩)
    intro s hs
    rw [gapCode_msg]
    cases s with
    | inl i => exact absurd (by simp) hs
    | inr p => rfl
  · obtain ⟨x, hx, hw⟩ := exists_dRel (gapCode δ) (gapSpace_ne_top K q)
    by_contra hlt
    obtain ⟨S, hS, hz⟩ := weight_le_iff.mp (le_refl (weight (gapCode δ x)))
    refine hδ S (by omega) ?_
    have h1 := gap_syndrome δ x
    have h2 : x none • δ ∈ Submodule.span K (gapVec K q '' (S : Set _)) := by
      rw [← h1]
      refine Submodule.sum_mem _ fun s _ => ?_
      by_cases hs : s ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
      · rw [hz s hs, zero_smul]
        exact Submodule.zero_mem _
    have h3 := Submodule.smul_mem _ (x none)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ (fun h => hx (mem_gapSpace.mpr h)), one_smul] at h3

variable [Infinite K]

theorem gapCode_common {δ : Fin q → K} (hq : 1 ≤ q) (hδ : Generic δ) :
    commonMoments (gapCode δ) (gapSpace K q) 2 ≠ ⊥ := by
  classical
  set Φ := gapCode δ
  set W := gapSpace K q
  set v := siteVec Φ W
  have hpair : ∀ p : Pairs q, v (Sum.inl p.1.1) + v (Sum.inl p.1.2) = v (Sum.inr p) := by
    intro p
    symm
    rw [← sub_eq_zero]
    show (wordSpace Φ W).mkQ (Pi.single (Sum.inr p) 1) - ((wordSpace Φ W).mkQ
      (Pi.single (Sum.inl p.1.1) 1) + (wordSpace Φ W).mkQ (Pi.single (Sum.inl p.1.2) 1)) = 0
    rw [← map_add, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Pi.single (some p) 1, mem_gapSpace.mpr (by simp), ?_⟩
    funext s
    cases s with
    | inl i =>
      show (Pi.single (some p) (1 : K) : Option (Pairs q) → K) none * δ i -
        ∑ p' : Pairs q, (Pi.single (some p) (1 : K) : Option (Pairs q) → K) (some p') *
          gapVec K q (Sum.inr p') i = _
      rw [Finset.sum_eq_single p]
      · simp [gapVec, Pi.single_apply]
      · intro p' _ hp'
        rw [Pi.single_eq_of_ne (fun h => hp' (Option.some_injective _ h)), zero_mul]
      · simp
    | inr p' =>
      show (Pi.single (some p) (1 : K) : Option (Pairs q) → K) (some p') = _
      simp [Pi.single_apply]
  have hred : redMap Φ W (gapMsg K q) = ∑ i, δ i • v (Sum.inl i) := by
    show (wordSpace Φ W).mkQ (gapCode δ (gapMsg K q)) = _
    rw [gapCode_msg]
    have h1 : ∀ i, δ i • v (Sum.inl i) =
        (wordSpace Φ W).mkQ (δ i • Pi.single (Sum.inl i) 1) := fun i => (map_smul _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum]
    congr 1
    funext s
    rw [Finset.sum_apply]
    cases s with
    | inl i =>
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hj (Sum.inl_injective h).symm), smul_zero]
      · simp
    | inr p => simp
  have hmem : tpow K 2 (redMap Φ W (gapMsg K q)) ∈ commonMoments Φ W 2 := by
    refine ⟨Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
    rw [hred]
    refine square_mem _ _ (fun i => siteVec_sq_mem Φ W _) (fun i j hij => ?_) δ
    have h := hpair ⟨(i, j), hij⟩
    rw [h]
    exact siteVec_sq_mem Φ W _
  have hne : redMap Φ W (gapMsg K q) ≠ 0 := by
    intro h
    have : gapMsg K q ∈ LinearMap.ker (redMap Φ W) := h
    rw [ker_redMap (gapCode_injective hq hδ)] at this
    exact one_ne_zero (α := K) (mem_gapSpace.mp this)
  intro h
  rw [h, Submodule.mem_bot] at hmem
  exact tpow_two_ne_zero hne hmem

/-- **Example 3.7.** `d_rel = q` and `τ = 1`. -/
theorem gap_example {δ : Fin q → K} (hq : 1 ≤ q) (hδ : Generic δ) :
    Function.Injective (gapCode δ) ∧ dRel (gapCode δ) (gapSpace K q) = q ∧
      tau (gapCode δ) (gapSpace K q) = 1 :=
  ⟨gapCode_injective hq hδ, gapCode_dRel hδ,
    tau_eq_one (gapCode_injective hq hδ) (gapSpace_ne_top K q) (gapCode_common hq hδ)⟩

/-- In characteristic zero every order from 2 on has a nonzero defect space. -/
theorem gap_defects [CharZero K] {δ : Fin q → K} (hq : 1 ≤ q) (hδ : Generic δ) {r : ℕ}
    (hr : 2 ≤ r) : codeDefect (gapCode δ) (gapSpace K q) r ≠ ⊥ := by
  rw [Ne, ← le_tau_iff_defect (gapCode_injective hq hδ) (gapSpace_ne_top K q),
    (gap_example hq hδ).2.2]
  omega

/-- Generic vectors exist over an infinite field. -/
theorem exists_generic (K : Type) [Field K] [Infinite K] (q : ℕ) : ∃ δ : Fin q → K, Generic δ := by
  classical
  let T : Finset (Submodule K (Fin q → K)) :=
    (Finset.univ.filter fun S : Finset (Fin q ⊕ Pairs q) => S.card < q).image
      fun S : Finset (Fin q ⊕ Pairs q) =>
        Submodule.span K (gapVec K q '' (S : Set (Fin q ⊕ Pairs q)))
  have hT : (⊤ : Submodule K (Fin q → K)) ∉ T := by
    intro h
    obtain ⟨S, hS, htop⟩ := Finset.mem_image.mp h
    have hc : S.card < q := (Finset.mem_filter.mp hS).2
    have h1 := finrank_span_finset_le_card (R := K) (S.image (gapVec K q))
    rw [Set.finrank, Finset.coe_image, htop, finrank_top, Module.finrank_fin_fun] at h1
    exact absurd (h1.trans Finset.card_image_le) (not_le.mpr hc)
  have h := Subspace.biUnion_ne_univ_of_top_notMem hT
  obtain ⟨δ, hδ⟩ := (Set.ne_univ_iff_exists_notMem _).mp h
  refine ⟨δ, fun S hS hmem => hδ ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩, hmem⟩

end Gap

end Nightfall.RealCond
