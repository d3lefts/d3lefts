import GEGK

/-! Proposition 7.5 (`prop:supportcore`): canonical support-component decomposition.

`S = supp ν` on a finite product alphabet; two points of `S` are joined when they differ in
at most one coordinate (the manuscript's "exactly one" edge relation together with the
reflexive closure, which has the same components). `D` is the connected-component label.

* `product_generator_determines_dLabel`: `D` is determined by every product-generating
  latent (every positive-mass component of every product generator lies in one class).
* `dLabel_maximal`: every statistic of `X` determined by every product generator factors
  through `D` on the support (explicit two-point product law plus point masses).
* `wyner_support_core_split`: `C_W(ν) = H(D) + Σ_d Pr(D = d) C_W(ν | D = d)`, for the
  original Route 1 `wynerCI` (nats).
* `component_cut_trivial`, `component_gk_subsingleton`: every conditional component law has
  trivial Gács–Körner part across every cut.
* `support_core_fixed_split`: the fixed-generator split of Theorem 7.2(e) holds with `D`
  in place of `K`; the per-read split is `read_component_info_split` with the same `ct`.

Homogeneous finite alphabet `α`, as in the Route 1 Wyner development. -/
namespace Nightfall.GEv6
open Finset Real
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture
open Nightfall.ProductSpace.Transfer

section SupportCore
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]

/-- Two points differ in at most one coordinate. -/
def OneDiff (x y : ι → α) : Prop := (univ.filter (fun j => x j ≠ y j)).card ≤ 1

theorem oneDiff_of_off {x y : ι → α} (i : ι) (h : ∀ j, j ≠ i → x j = y j) : OneDiff x y := by
  unfold OneDiff
  calc (univ.filter fun j => x j ≠ y j).card ≤ ({i} : Finset ι).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_singleton]
        by_contra hji
        exact hj.2 (h j hji)
    _ = 1 := Finset.card_singleton i

/-- Two distinct points at distance at most one differ at exactly one coordinate `i`. -/
theorem oneDiff_unique {x y : ι → α} (h : OneDiff x y) (hne : x ≠ y) :
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hxj
  have hmem : ∀ k, x k ≠ y k → k ∈ univ.filter (fun j => x j ≠ y j) :=
    fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  exact hj (Finset.card_le_one.mp h j (hmem j hxj) i (hmem i hi))

inductive HamPath (nu : (ι → α) → ℝ) : PosSupport nu → PosSupport nu → Prop where
  | refl (x) : HamPath nu x x
  | edge (x y) : OneDiff x.val y.val → HamPath nu x y
  | symm {x y} : HamPath nu x y → HamPath nu y x
  | trans {x y z} : HamPath nu x y → HamPath nu y z → HamPath nu x z

def hamSetoid (nu : (ι → α) → ℝ) : Setoid (PosSupport nu) where
  r := HamPath nu
  iseqv := ⟨HamPath.refl, HamPath.symm, HamPath.trans⟩

/-- Canonical support components (coordinate-edge graph on the positive support). -/
abbrev DLabel (nu : (ι → α) → ℝ) := Quotient (hamSetoid nu)

noncomputable instance dLabelFintype (nu : (ι → α) → ℝ) : Fintype (DLabel nu) := by
  classical
  exact Fintype.ofSurjective (Quotient.mk (hamSetoid nu)) Quotient.mk_surjective

noncomputable instance dLabelDecidableEq (nu : (ι → α) → ℝ) : DecidableEq (DLabel nu) :=
  Classical.decEq _

/-- The component label `D(x)`; off the support an arbitrary positive class is used. -/
noncomputable def dLabel (nu : (ι → α) → ℝ) (x₀ : PosSupport nu) (x : ι → α) : DLabel nu := by
  classical
  exact if h : 0 < nu x then Quotient.mk (hamSetoid nu) ⟨x, h⟩ else Quotient.mk (hamSetoid nu) x₀

theorem dLabel_on_support (nu : (ι → α) → ℝ) (x₀ : PosSupport nu) (x : ι → α)
    (hx : 0 < nu x) : dLabel nu x₀ x = Quotient.mk (hamSetoid nu) ⟨x, hx⟩ := by
  unfold dLabel
  rw [dif_pos hx]

theorem dLabel_edge (nu : (ι → α) → ℝ) (x₀ : PosSupport nu) {x y : ι → α}
    (hx : 0 < nu x) (hy : 0 < nu y) (h : OneDiff x y) : dLabel nu x₀ x = dLabel nu x₀ y := by
  rw [dLabel_on_support nu x₀ x hx, dLabel_on_support nu x₀ y hy]
  exact Quotient.sound (HamPath.edge _ _ h)

theorem dLabel_positive_mass (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : PosSupport nu) (k : DLabel nu) : 0 < sliceMass (dLabel nu x₀) nu k := by
  classical
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective k
  have he := dLabel_on_support nu x₀ x.val x.property
  have hle : (if dLabel nu x₀ x.val = Quotient.mk (hamSetoid nu) x then nu x.val else 0) ≤
      sliceMass (dLabel nu x₀) nu (Quotient.mk (hamSetoid nu) x) := by
    unfold sliceMass
    have hn (y : ι → α) : 0 ≤ (if dLabel nu x₀ y = Quotient.mk (hamSetoid nu) x
        then nu y else 0) := by
      by_cases h : dLabel nu x₀ y = Quotient.mk (hamSetoid nu) x
      · simp [h, hnu y]
      · simp [h]
    exact Finset.single_le_sum (fun y _ => hn y) (mem_univ x.val)
  rw [if_pos he] at hle
  exact x.property.trans_le hle

theorem hybrid_empty (z x : ι → α) : hybrid ∅ z x = x := by
  funext i
  simp [hybrid]

theorem hybrid_univ (z x : ι → α) : hybrid univ z x = z := by
  funext i
  simp [hybrid]

/-- Generator components charge only support points. -/
theorem generator_support_positive (nu : (ι → α) → ℝ) (G : Generator ProductAllowed nu)
    (t : Fin G.n) (hw : 0 < G.w t) (z : ι → α) (hz : 0 < G.Q t z) : 0 < nu z := by
  have hle : G.w t * G.Q t z ≤ ∑ s, G.w s * G.Q s z :=
    Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s z)) (mem_univ t)
  have he := congrFun G.output z
  unfold mixture at he
  rw [← he]
  exact (mul_pos hw hz).trans_le hle

/-- **`D` is determined by every product-generating latent.** Inside one positive product
component, changing one coordinate at a time from `x` to the reference point stays in the
product support (hybrid closure), hence in `S`. -/
theorem product_generator_determines_dLabel (nu : (ι → α) → ℝ) (x₀ : PosSupport nu)
    (G : Generator ProductAllowed nu) :
    ∃ ct : Fin G.n → DLabel nu, ∀ t x, G.w t * G.Q t x ≠ 0 → dLabel nu x₀ x = ct t := by
  classical
  have hpos : ∀ t, ∃ x, 0 < G.Q t x := by
    intro t
    by_contra! h
    have hz : (∑ x, G.Q t x) ≤ 0 := Finset.sum_nonpos fun x _ => h x
    rw [G.Q_total] at hz
    norm_num at hz
  choose z hz using hpos
  refine ⟨fun t => dLabel nu x₀ (z t), ?_⟩
  intro t x htx
  have hw : 0 < G.w t := by
    by_contra! h
    have he := le_antisymm h (G.w_nonneg t)
    simp [he] at htx
  have hQx : 0 < G.Q t x := by
    by_contra! h
    have he := le_antisymm h (G.Q_nonneg t x)
    simp [he] at htx
  have hn := generator_support_positive nu G t hw
  have key : ∀ S : Finset ι, dLabel nu x₀ x = dLabel nu x₀ (hybrid S (z t) x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [hybrid_empty]
    | @insert i S hi ih =>
      rw [ih]
      apply dLabel_edge nu x₀
        (hn _ (product_positive_hybrid _ (G.Q_allowed t) S (z t) x (hz t) hQx))
        (hn _ (product_positive_hybrid _ (G.Q_allowed t) (insert i S) (z t) x (hz t) hQx))
      exact oneDiff_of_off i (fun j hj => by simp [hybrid, Finset.mem_insert, hj])
  have h := key univ
  rwa [hybrid_univ] at h

/-! ### Maximality: an explicit admissible generator for every edge -/

/-- Point-mass coordinate law. -/
def pointP (z : ι → α) : ι → α → ℝ := fun j a => if a = z j then 1 else 0

/-- Coordinate laws of the uniform law on `{x, y}` when `x, y` differ only at `i`. -/
noncomputable def pairP (i : ι) (x y : ι → α) : ι → α → ℝ := fun j a =>
  if j = i then (if a = x i then 1 / 2 else 0) + (if a = y i then 1 / 2 else 0)
  else (if a = x j then 1 else 0)

theorem pointP_allowed (z : ι → α) :
    (∀ j a, 0 ≤ pointP z j a) ∧ (∀ j, ∑ a, pointP z j a = 1) := by
  refine ⟨fun j a => by simp only [pointP]; split <;> norm_num, fun j => ?_⟩
  simp only [pointP]
  rw [Finset.sum_ite_eq']
  simp

theorem pairP_allowed (i : ι) (x y : ι → α) :
    (∀ j a, 0 ≤ pairP i x y j a) ∧ (∀ j, ∑ a, pairP i x y j a = 1) := by
  refine ⟨fun j a => ?_, fun j => ?_⟩
  · simp only [pairP]
    split_ifs <;> norm_num
  · simp only [pairP]
    by_cases hj : j = i
    · simp only [if_pos hj]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      norm_num
    · simp only [if_neg hj]
      rw [Finset.sum_ite_eq']
      simp

theorem prodMass_pointP (z v : ι → α) : prodMass (pointP z) v = if v = z then 1 else 0 := by
  show (∏ j, pointP z j (v j)) = _
  by_cases h : v = z
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j _
    simp [pointP, h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ z j := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pointP, hj])

theorem prodMass_pairP (i : ι) (x y : ι → α) (hi : x i ≠ y i)
    (hoff : ∀ j, j ≠ i → x j = y j) (v : ι → α) :
    prodMass (pairP i x y) v = (if v = x then 1 / 2 else 0) + (if v = y then 1 / 2 else 0) := by
  have hsplit : prodMass (pairP i x y) v =
      pairP i x y i (v i) * ∏ j ∈ univ.erase i, pairP i x y j (v j) :=
    (Finset.mul_prod_erase univ (fun j => pairP i x y j (v j)) (Finset.mem_univ i)).symm
  have hP : pairP i x y i (v i) =
      (if v i = x i then 1 / 2 else 0) + (if v i = y i then 1 / 2 else 0) := by
    simp [pairP]
  have hxy : x ≠ y := fun h => hi (congrFun h i)
  rw [hsplit, hP]
  by_cases hoffv : ∀ j ∈ univ.erase i, v j = x j
  · have hone : ∏ j ∈ univ.erase i, pairP i x y j (v j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [pairP, hji, hoffv j hj]
    rw [hone, mul_one]
    have hvx_of : v i = x i → v = x := fun hvx => funext fun j => by
      by_cases hj : j = i
      · rw [hj]
        exact hvx
      · exact hoffv j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hvy_of : v i = y i → v = y := fun hvy => funext fun j => by
      by_cases hj : j = i
      · rw [hj]
        exact hvy
      · exact (hoffv j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).trans (hoff j hj)
    by_cases hvx : v i = x i
    · have hnvy : ¬ v i = y i := fun h => hi (hvx.symm.trans h)
      have hvy' : ¬ v = y := fun h => hnvy (congrFun h i)
      rw [if_pos hvx, if_neg hnvy, if_pos (hvx_of hvx), if_neg hvy']
    · have hnvx' : ¬ v = x := fun h => hvx (congrFun h i)
      by_cases hvy : v i = y i
      · rw [if_neg hvx, if_pos hvy, if_neg hnvx', if_pos (hvy_of hvy)]
      · have hny : ¬ v = y := fun h => hvy (congrFun h i)
        rw [if_neg hvx, if_neg hvy, if_neg hnvx', if_neg hny]
  · push_neg at hoffv
    obtain ⟨j, hj, hvj⟩ := hoffv
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hzero : ∏ j ∈ univ.erase i, pairP i x y j (v j) = 0 :=
      Finset.prod_eq_zero hj (by simp [pairP, hji, hvj])
    have hnx : ¬ v = x := fun h => hvj (congrFun h j)
    have hny : ¬ v = y := fun h => hvj ((congrFun h j).trans (hoff j hji).symm)
    rw [hzero, mul_zero, if_neg hnx, if_neg hny, add_zero]

/-- **Maximality.** Every statistic of `X` determined by every product-generating latent
factors through `D` on the support. -/
theorem dLabel_maximal {L : Type} (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (hnu1 : ∑ x, nu x = 1) (x₀ : PosSupport nu) (f : (ι → α) → L)
    (hf : ∀ G : Generator ProductAllowed nu, ∃ ct : Fin G.n → L,
      ∀ t x, G.w t * G.Q t x ≠ 0 → f x = ct t) :
    ∃ F : DLabel nu → L, ∀ x, 0 < nu x → F (dLabel nu x₀ x) = f x := by
  classical
  -- `f` agrees across every edge of the support graph.
  have hedge : ∀ x y : PosSupport nu, OneDiff x.val y.val → f x.val = f y.val := by
    intro x y hxy
    by_cases hne : x.val = y.val
    · rw [hne]
    obtain ⟨i, hi, hoff⟩ := oneDiff_unique hxy hne
    set m : ℝ := min (nu x.val) (nu y.val) with hm
    have hm0 : 0 < m := lt_min x.property y.property
    let u : (ι → α) → ℝ := prodMass (pairP i x.val y.val)
    have hu := prodMass_pairP i x.val y.val hi hoff
    have hmu : ∀ z, m * u z ≤ nu z := by
      intro z
      show m * prodMass (pairP i x.val y.val) z ≤ nu z
      rw [hu z]
      by_cases hzx : z = x.val
      · rw [hzx, if_pos rfl, if_neg hne]
        have : m ≤ nu x.val := min_le_left _ _
        linarith
      · by_cases hzy : z = y.val
        · rw [hzy, if_neg (fun h => hne h.symm), if_pos rfl]
          have : m ≤ nu y.val := min_le_right _ _
          linarith
        · rw [if_neg hzx, if_neg hzy]
          simp [hnu z]
    -- latent: `none` carries the two-point product law, `some z` a point mass at `z`
    let w : Option (ι → α) → ℝ := fun o => match o with
      | none => m
      | some z => nu z - m * u z
    let Q : Option (ι → α) → (ι → α) → ℝ := fun o => match o with
      | none => u
      | some z => prodMass (pointP z)
    have hw0 : ∀ o, 0 ≤ w o := by
      intro o
      cases o with
      | none => exact hm0.le
      | some z => exact sub_nonneg.mpr (hmu z)
    have hu1 : ∑ z, u z = 1 := prodMass_total _ (pairP_allowed i x.val y.val).2
    have hw1 : ∑ o, w o = 1 := by
      rw [Fintype.sum_option]
      show m + ∑ z, (nu z - m * u z) = 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu1, hnu1]
      ring
    have hQ0 : ∀ o z, 0 ≤ Q o z := by
      intro o z
      cases o with
      | none => exact Finset.prod_nonneg fun j _ => (pairP_allowed i x.val y.val).1 j (z j)
      | some p => exact Finset.prod_nonneg fun j _ => (pointP_allowed p).1 j (z j)
    have hQ1 : ∀ o, ∑ z, Q o z = 1 := by
      intro o
      cases o with
      | none => exact hu1
      | some p => exact prodMass_total _ (pointP_allowed p).2
    have hA : ∀ o, ProductAllowed (Q o) := by
      intro o
      cases o with
      | none => exact ⟨_, (pairP_allowed i x.val y.val).1, (pairP_allowed i x.val y.val).2, rfl⟩
      | some p => exact ⟨_, (pointP_allowed p).1, (pointP_allowed p).2, rfl⟩
    have hout : mixture w Q = nu := by
      funext v
      unfold mixture
      rw [Fintype.sum_option]
      show m * u v + ∑ z, (nu z - m * u z) * prodMass (pointP z) v = nu v
      simp only [prodMass_pointP]
      have hs : ∑ z, (nu z - m * u z) * (if v = z then (1 : ℝ) else 0) = nu v - m * u v := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      rw [hs]
      ring
    -- explicit Fin-indexed generator, so that its components are known
    let e := Fintype.equivFin (Option (ι → α))
    let G : Generator ProductAllowed nu :=
      { n := Fintype.card (Option (ι → α))
        w := fun s => w (e.symm s)
        Q := fun s => Q (e.symm s)
        w_nonneg := fun s => hw0 (e.symm s)
        w_total := (Equiv.sum_comp e.symm w).trans hw1
        Q_nonneg := fun s z => hQ0 (e.symm s) z
        Q_total := fun s => hQ1 (e.symm s)
        Q_allowed := fun s => hA (e.symm s)
        output := by
          funext v
          have h := congrFun hout v
          unfold mixture at h ⊢
          rw [← h]
          exact Equiv.sum_comp e.symm (fun o => w o * Q o v) }
    obtain ⟨ct, hct⟩ := hf G
    have hx2 : prodMass (pairP i x.val y.val) x.val = 1 / 2 := by rw [hu]; simp [hne]
    have hy2 : prodMass (pairP i x.val y.val) y.val = 1 / 2 := by
      rw [hu]
      have hyx : y.val ≠ x.val := fun h => hne h.symm
      simp [hyx]
    have hGx : G.w (e none) * G.Q (e none) x.val ≠ 0 := by
      show w (e.symm (e none)) * Q (e.symm (e none)) x.val ≠ 0
      rw [Equiv.symm_apply_apply]
      show m * prodMass (pairP i x.val y.val) x.val ≠ 0
      rw [hx2]
      exact mul_ne_zero hm0.ne' (by norm_num)
    have hGy : G.w (e none) * G.Q (e none) y.val ≠ 0 := by
      show w (e.symm (e none)) * Q (e.symm (e none)) y.val ≠ 0
      rw [Equiv.symm_apply_apply]
      show m * prodMass (pairP i x.val y.val) y.val ≠ 0
      rw [hy2]
      exact mul_ne_zero hm0.ne' (by norm_num)
    exact (hct _ _ hGx).trans (hct _ _ hGy).symm
  have hpath : ∀ x y : PosSupport nu, HamPath nu x y → f x.val = f y.val := by
    intro x y h
    induction h with
    | refl x => rfl
    | edge x y h => exact hedge x y h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  let F : DLabel nu → L := Quotient.lift (fun x : PosSupport nu => f x.val)
    (fun x y h => hpath x y h)
  refine ⟨F, ?_⟩
  intro x hx
  rw [dLabel_on_support nu x₀ x hx]
  rfl

/-- **Optimized support-core Wyner decomposition** (nats):
`C_W(ν) = H(D) + Σ_d Pr(D = d) C_W(ν | D = d)`. -/
theorem wyner_support_core_split (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (hnu1 : ∑ x, nu x = 1) (x₀ : PosSupport nu) :
    wynerCI nu = entropy (sliceMass (dLabel nu x₀) nu) +
      ∑ k, sliceMass (dLabel nu x₀) nu k * wynerCI (conditionalMass (dLabel nu x₀) nu k) := by
  classical
  have hk := dLabel_positive_mass nu hnu x₀
  have hex (k : DLabel nu) : ∃ G : Generator ProductAllowed (conditionalMass (dLabel nu x₀) nu k),
      ∀ H : Generator ProductAllowed (conditionalMass (dLabel nu x₀) nu k), G.cost ≤ H.cost :=
    wyner_generator_exists _ (conditional_nonneg (dLabel nu x₀) nu hnu k)
      (conditional_total (dLabel nu x₀) nu k (hk k).ne')
  choose G hG using hex
  have h := optimized_component_minimum ProductAllowed nu (dLabel nu x₀) hnu hnu1 hk
    (product_generator_determines_dLabel nu x₀) G hG
  have he (k : DLabel nu) := wyner_minimum_cost _ (G k) (hG k)
  unfold wynerCI
  rw [← generator_values_eq_wyner nu, h.csInf_eq]
  change entropy (sliceMass (dLabel nu x₀) nu) + ∑ k, sliceMass (dLabel nu x₀) nu k * (G k).cost =
    entropy (sliceMass (dLabel nu x₀) nu) +
      ∑ k, sliceMass (dLabel nu x₀) nu k * wynerCI (conditionalMass (dLabel nu x₀) nu k)
  simp only [he]

/-! ### Components are cut-trivial -/

theorem conditional_pos_iff (nu : (ι → α) → ℝ) (x₀ : PosSupport nu) (hnu : ∀ x, 0 ≤ nu x)
    (k : DLabel nu) (x : ι → α) :
    0 < conditionalMass (dLabel nu x₀) nu k x ↔ dLabel nu x₀ x = k ∧ 0 < nu x := by
  have hs := dLabel_positive_mass nu hnu x₀ k
  unfold conditionalMass
  constructor
  · intro h
    by_cases hx : dLabel nu x₀ x = k
    · rw [if_pos hx] at h
      exact ⟨hx, (div_pos_iff_of_pos_right hs).mp h⟩
    · rw [if_neg hx, zero_div] at h
      exact absurd h (lt_irrefl 0)
  · rintro ⟨hx, hpos⟩
    rw [if_pos hx]
    exact div_pos hpos hs

/-- **Every component law is cut-trivial:** within one component, any two positive points
are joined by a path of cut edges, for every cut. -/
theorem component_cut_trivial (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : PosSupport nu) (k : DLabel nu) (A : Finset ι)
    (u v : PosSupport (conditionalMass (dLabel nu x₀) nu k)) :
    CutPath (conditionalMass (dLabel nu x₀) nu k) A u v := by
  classical
  have lift : ∀ a : PosSupport nu, dLabel nu x₀ a.val = k → 0 < (conditionalMass (dLabel nu x₀) nu k) a.val :=
    fun a ha => (conditional_pos_iff nu x₀ hnu k a.val).mpr ⟨ha, a.property⟩
  have hclass : ∀ a b : PosSupport nu, HamPath nu a b →
      dLabel nu x₀ a.val = dLabel nu x₀ b.val := by
    intro a b hab
    rw [dLabel_on_support nu x₀ a.val a.property, dLabel_on_support nu x₀ b.val b.property]
    exact Quotient.sound hab
  have transfer : ∀ a b : PosSupport nu, HamPath nu a b →
      ∀ (ha : dLabel nu x₀ a.val = k) (hb : dLabel nu x₀ b.val = k),
        CutPath (conditionalMass (dLabel nu x₀) nu k) A ⟨a.val, lift a ha⟩ ⟨b.val, lift b hb⟩ := by
    intro a b hab
    induction hab with
    | refl a =>
      intro ha hb
      exact CutPath.refl _
    | edge a b h =>
      intro ha hb
      by_cases hA : ∀ j ∈ A, a.val j = b.val j
      · exact CutPath.left _ _ hA
      · push_neg at hA
        obtain ⟨j, hjA, hj⟩ := hA
        have hne : a.val ≠ b.val := fun e => hj (congrFun e j)
        obtain ⟨i, hi, hoff⟩ := oneDiff_unique h hne
        have hji : j = i := by
          by_contra hji
          exact hj (hoff j hji)
        have hiA : i ∈ A := by
          rw [← hji]
          exact hjA
        apply CutPath.right
        intro l hl
        have hlA : l ∉ A := (Finset.mem_sdiff.mp hl).2
        have hli : l ≠ i := by
          intro e
          apply hlA
          rw [e]
          exact hiA
        exact hoff l hli
    | @symm a b hab ih =>
      intro hb ha
      exact CutPath.symm (ih ha hb)
    | @trans a b c hab hbc ih ih' =>
      intro ha hc
      have hb : dLabel nu x₀ b.val = k := (hclass a b hab).symm.trans ha
      exact CutPath.trans (ih ha hb) (ih' hb hc)
  have hu := (conditional_pos_iff nu x₀ hnu k u.val).mp u.property
  have hv := (conditional_pos_iff nu x₀ hnu k v.val).mp v.property
  have hpath : HamPath nu ⟨u.val, hu.2⟩ ⟨v.val, hv.2⟩ := by
    have he : Quotient.mk (hamSetoid nu) ⟨u.val, hu.2⟩ = Quotient.mk (hamSetoid nu) ⟨v.val, hv.2⟩ := by
      rw [← dLabel_on_support nu x₀ u.val hu.2, ← dLabel_on_support nu x₀ v.val hv.2, hu.1, hv.1]
    exact Quotient.exact he
  exact transfer _ _ hpath hu.1 hv.1

/-- Consequently the canonical Gács–Körner label of each component law is trivial across
every cut. -/
theorem component_gk_subsingleton (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : PosSupport nu) (k : DLabel nu) (A : Finset ι) :
    Subsingleton (GKLabel (conditionalMass (dLabel nu x₀) nu k) A) := by
  constructor
  intro p q
  induction p using Quotient.ind
  induction q using Quotient.ind
  exact Quotient.sound (component_cut_trivial nu hnu x₀ k A _ _)

/-- **Theorem 7.2(e) with `D` in place of `K`** (fixed generator): every product generator
`G` of `ν` has a latent coarsening `ct` with `D = ct` on its support, so its information
splits into the entropy of the component label and the average within-component
information. The per-read version is `read_component_info_split` with the same `ct`. -/
theorem support_core_fixed_split (nu : (ι → α) → ℝ) (x₀ : PosSupport nu)
    (G : Generator ProductAllowed nu) :
    ∃ ct : Fin G.n → DLabel nu,
      (∀ t x, G.w t * G.Q t x ≠ 0 → dLabel nu x₀ x = ct t) ∧
      G.cost = entropy (sliceMass ct G.w) +
        ∑ k, sliceMass ct G.w k * generatorInfo (conditionalMass ct G.w k) G.Q := by
  classical
  obtain ⟨ct, hct⟩ := product_generator_determines_dLabel nu x₀ G
  exact ⟨ct, hct, fixed_generator_component_split (dLabel nu x₀) ct G.w G.Q
    G.w_nonneg G.Q_nonneg G.Q_total hct⟩

end SupportCore
end Nightfall.GEv6
