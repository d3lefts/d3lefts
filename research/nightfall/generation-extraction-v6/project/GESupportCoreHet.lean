import GESupportCore

/-! Proposition 7.5 (`prop:supportcore`) on a heterogeneous finite product alphabet
`Ω = ∏_j A_j`, with the manuscript's Section 7 definition of multivariate Wyner common
information: `C_W(ν) = inf { I(Θ; X) : Θ a finite product decomposition of ν }` (nats).

* `wynerH_const_eq_wynerCI`: for a constant alphabet this is the Route 1 `wynerCI`.
* `wynerH_generator_exists`: the infimum is attained (compactness of product laws).
* `productH_generator_determines_dLabelH`, `dLabelH_maximal`, `wynerH_support_core_split`,
  `componentH_cut_common_trivial`, `supportH_core_fixed_split`: the five clauses of
  Proposition 7.5 for every finite product alphabet. -/
namespace Nightfall.GEv6.Het
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- The heterogeneous product space `∏_j A_j`. -/
abbrev Omega (A : ι → Type) := ∀ j, A j

/-- Product mass function with coordinate laws `P j`. -/
def prodH (P : ∀ j, A j → ℝ) (x : Omega A) : ℝ := ∏ j, P j (x j)

/-- Product laws on `∏_j A_j`. -/
def ProductAllowedH (q : Omega A → ℝ) : Prop :=
  ∃ P : ∀ j, A j → ℝ, (∀ j a, 0 ≤ P j a) ∧ (∀ j, ∑ a, P j a = 1) ∧ q = prodH P

/-- Multivariate Wyner common information (nats), Section 7 definition. -/
noncomputable def wynerH (nu : Omega A → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ G : Generator (ProductAllowedH (A := A)) nu, G.cost = v}

theorem prodH_total (P : ∀ j, A j → ℝ) (hP1 : ∀ j, ∑ a, P j a = 1) :
    ∑ x : Omega A, prodH P x = 1 := by
  unfold prodH
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [hP1]

theorem productH_prob (q : Omega A → ℝ) (hq : ProductAllowedH q) :
    (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 := by
  obtain ⟨P, hP0, hP1, rfl⟩ := hq
  exact ⟨fun x => Finset.prod_nonneg fun j _ => hP0 j (x j), prodH_total P hP1⟩

theorem productH_compact : IsCompact {q : Omega A → ℝ | ProductAllowedH q} := by
  let S : Set (∀ j, A j → ℝ) := Set.pi Set.univ (fun j => stdSimplex ℝ (A j))
  have hS : IsCompact S := isCompact_univ_pi (fun j => by
    first
      | exact isCompact_stdSimplex (A j)
      | exact isCompact_stdSimplex ℝ (A j)
      | exact isCompact_stdSimplex)
  have hcont : Continuous (fun P : (∀ j, A j → ℝ) => prodH P) := by
    apply continuous_pi
    intro x
    unfold prodH
    exact continuous_finset_prod _ (fun j _ => (continuous_apply (x j)).comp (continuous_apply j))
  have he : {q : Omega A → ℝ | ProductAllowedH q} = (fun P => prodH P) '' S := by
    ext q
    constructor
    · rintro ⟨P, hP0, hP1, rfl⟩
      exact ⟨P, fun j _ => ⟨hP0 j, hP1 j⟩, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P, fun j => (hP j (Set.mem_univ j)).1, fun j => (hP j (Set.mem_univ j)).2, rfl⟩
  rw [he]
  exact hS.image hcont

/-- Point-mass coordinate laws. -/
def pointPH (z : Omega A) : ∀ j, A j → ℝ := fun j a => if a = z j then 1 else 0

theorem pointPH_allowed (z : Omega A) :
    (∀ j a, 0 ≤ pointPH z j a) ∧ (∀ j, ∑ a, pointPH z j a = 1) := by
  refine ⟨fun j a => by simp only [pointPH]; split <;> norm_num, fun j => ?_⟩
  simp only [pointPH]
  rw [Finset.sum_ite_eq']
  simp

theorem prodH_pointPH (z v : Omega A) : prodH (pointPH z) v = if v = z then 1 else 0 := by
  show (∏ j, pointPH z j (v j)) = _
  by_cases h : v = z
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j _
    simp [pointPH, h]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ z j := by
      by_contra hall
      push_neg at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pointPH, hj])

/-- The point-mass decomposition is a product generator for every law. -/
theorem generatorH_nonempty (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1) :
    Nonempty (Generator (ProductAllowedH (A := A)) nu) := by
  classical
  have hout : mixture (fun z => nu z) (fun z => prodH (pointPH z)) = nu := by
    funext v
    unfold mixture
    simp only [prodH_pointPH, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  obtain ⟨G, _⟩ := finite_generator_of_mixture (ProductAllowedH (A := A)) nu
    (fun z => nu z) (fun z => prodH (pointPH z)) hnu hnu1
    (fun z x => Finset.prod_nonneg fun j _ => (pointPH_allowed z).1 j (x j))
    (fun z => prodH_total _ (pointPH_allowed z).2)
    (fun z => ⟨_, (pointPH_allowed z).1, (pointPH_allowed z).2, rfl⟩) hout
  exact ⟨G⟩

/-- The infimum defining `C_W` is attained. -/
theorem wynerH_generator_exists (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1) :
    ∃ G : Generator (ProductAllowedH (A := A)) nu,
      ∀ H : Generator (ProductAllowedH (A := A)) nu, G.cost ≤ H.cost := by
  obtain ⟨G₀⟩ := generatorH_nonempty nu hnu hnu1
  exact compact_generator_minimum _ productH_compact (fun q hq => productH_prob q hq) nu G₀

theorem wynerH_minimum_cost (nu : Omega A → ℝ) (G : Generator (ProductAllowedH (A := A)) nu)
    (hmin : ∀ H : Generator (ProductAllowedH (A := A)) nu, G.cost ≤ H.cost) :
    wynerH nu = G.cost := by
  unfold wynerH
  have hleast : IsLeast {v : ℝ | ∃ H : Generator (ProductAllowedH (A := A)) nu, H.cost = v}
      G.cost := by
    refine ⟨⟨G, rfl⟩, ?_⟩
    rintro v ⟨H, rfl⟩
    exact hmin H
  exact hleast.csInf_eq

/-- For a constant alphabet the Section 7 definition is the Route 1 `wynerCI`. -/
theorem wynerH_const_eq_wynerCI {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (nu : (ι → α) → ℝ) :
    wynerH (A := fun _ : ι => α) nu = Nightfall.Route1Polylog.wynerCI nu := by
  have hset : {v : ℝ | ∃ G : Generator (ProductAllowedH (A := fun _ : ι => α)) nu, G.cost = v} =
      {v : ℝ | ∃ G : Generator ProductAllowed nu, G.cost = v} := by
    ext v
    constructor
    · rintro ⟨G, rfl⟩
      exact ⟨⟨G.n, G.w, G.Q, G.w_nonneg, G.w_total, G.Q_nonneg, G.Q_total, G.Q_allowed,
        G.output⟩, rfl⟩
    · rintro ⟨G, rfl⟩
      exact ⟨⟨G.n, G.w, G.Q, G.w_nonneg, G.w_total, G.Q_nonneg, G.Q_total, G.Q_allowed,
        G.output⟩, rfl⟩
  unfold wynerH Nightfall.Route1Polylog.wynerCI
  rw [hset, generator_values_eq_wyner nu]

/-! ### Hybrids and the support graph -/

/-- Take coordinates in `S` from `x` and the rest from `y`. -/
def hybridH (S : Finset ι) (x y : Omega A) : Omega A := fun i => if i ∈ S then x i else y i

theorem hybridH_empty (z x : Omega A) : hybridH ∅ z x = x := by
  funext i
  simp [hybridH]

theorem hybridH_univ (z x : Omega A) : hybridH univ z x = z := by
  funext i
  simp [hybridH]

theorem productH_positive_hybrid (Q : Omega A → ℝ) (hQ : ProductAllowedH Q) (S : Finset ι)
    (x y : Omega A) (hx : 0 < Q x) (hy : 0 < Q y) : 0 < Q (hybridH S x y) := by
  obtain ⟨P, hP0, _, rfl⟩ := hQ
  have hfactor (z : Omega A) (hz : 0 < prodH P z) (i : ι) : 0 < P i (z i) := by
    by_contra! h
    have hzero := le_antisymm h (hP0 i (z i))
    unfold prodH at hz
    have hz' : (∏ j, P j (z j)) = 0 := Finset.prod_eq_zero (mem_univ i) hzero
    rw [hz'] at hz
    exact (lt_irrefl 0) hz
  unfold prodH
  apply Finset.prod_pos
  intro i _
  unfold hybridH
  split
  · exact hfactor x hx i
  · exact hfactor y hy i

/-- Points of positive mass. -/
abbrev PosSupportH (nu : Omega A → ℝ) := {x : Omega A // 0 < nu x}

/-- Two points differ in at most one coordinate. -/
def OneDiffH (x y : Omega A) : Prop := (univ.filter (fun j => x j ≠ y j)).card ≤ 1

theorem oneDiffH_of_off {x y : Omega A} (i : ι) (h : ∀ j, j ≠ i → x j = y j) :
    OneDiffH x y := by
  unfold OneDiffH
  calc (univ.filter fun j => x j ≠ y j).card ≤ ({i} : Finset ι).card := by
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_singleton]
        by_contra hji
        exact hj.2 (h j hji)
    _ = 1 := Finset.card_singleton i

theorem oneDiffH_unique {x y : Omega A} (h : OneDiffH x y) (hne : x ≠ y) :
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

inductive HamPathH (nu : Omega A → ℝ) : PosSupportH nu → PosSupportH nu → Prop where
  | refl (x) : HamPathH nu x x
  | edge (x y) : OneDiffH x.val y.val → HamPathH nu x y
  | symm {x y} : HamPathH nu x y → HamPathH nu y x
  | trans {x y z} : HamPathH nu x y → HamPathH nu y z → HamPathH nu x z

def hamSetoidH (nu : Omega A → ℝ) : Setoid (PosSupportH nu) where
  r := HamPathH nu
  iseqv := ⟨HamPathH.refl, HamPathH.symm, HamPathH.trans⟩

/-- Canonical support components `D`. -/
abbrev DLabelH (nu : Omega A → ℝ) := Quotient (hamSetoidH nu)

noncomputable instance dLabelHFintype (nu : Omega A → ℝ) : Fintype (DLabelH nu) := by
  classical
  exact Fintype.ofSurjective (Quotient.mk (hamSetoidH nu)) Quotient.mk_surjective

noncomputable instance dLabelHDecidableEq (nu : Omega A → ℝ) : DecidableEq (DLabelH nu) :=
  Classical.decEq _

noncomputable def dLabelH (nu : Omega A → ℝ) (x₀ : PosSupportH nu) (x : Omega A) :
    DLabelH nu := by
  classical
  exact if h : 0 < nu x then Quotient.mk (hamSetoidH nu) ⟨x, h⟩ else Quotient.mk (hamSetoidH nu) x₀

theorem dLabelH_on_support (nu : Omega A → ℝ) (x₀ : PosSupportH nu) (x : Omega A)
    (hx : 0 < nu x) : dLabelH nu x₀ x = Quotient.mk (hamSetoidH nu) ⟨x, hx⟩ := by
  unfold dLabelH
  rw [dif_pos hx]

theorem dLabelH_edge (nu : Omega A → ℝ) (x₀ : PosSupportH nu) {x y : Omega A}
    (hx : 0 < nu x) (hy : 0 < nu y) (h : OneDiffH x y) : dLabelH nu x₀ x = dLabelH nu x₀ y := by
  rw [dLabelH_on_support nu x₀ x hx, dLabelH_on_support nu x₀ y hy]
  exact Quotient.sound (HamPathH.edge _ _ h)

theorem dLabelH_positive_mass (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : PosSupportH nu) (k : DLabelH nu) : 0 < sliceMass (dLabelH nu x₀) nu k := by
  classical
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective k
  have he := dLabelH_on_support nu x₀ x.val x.property
  have hle : (if dLabelH nu x₀ x.val = Quotient.mk (hamSetoidH nu) x then nu x.val else 0) ≤
      sliceMass (dLabelH nu x₀) nu (Quotient.mk (hamSetoidH nu) x) := by
    unfold sliceMass
    have hn (y : Omega A) : 0 ≤ (if dLabelH nu x₀ y = Quotient.mk (hamSetoidH nu) x
        then nu y else 0) := by
      by_cases h : dLabelH nu x₀ y = Quotient.mk (hamSetoidH nu) x
      · simp [h, hnu y]
      · simp [h]
    exact Finset.single_le_sum (fun y _ => hn y) (mem_univ x.val)
  rw [if_pos he] at hle
  exact x.property.trans_le hle

theorem generatorH_support_positive (nu : Omega A → ℝ)
    (G : Generator (ProductAllowedH (A := A)) nu) (t : Fin G.n) (hw : 0 < G.w t)
    (z : Omega A) (hz : 0 < G.Q t z) : 0 < nu z := by
  have hle : G.w t * G.Q t z ≤ ∑ s, G.w s * G.Q s z :=
    Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s z)) (mem_univ t)
  have he := congrFun G.output z
  unfold mixture at he
  rw [← he]
  exact (mul_pos hw hz).trans_le hle

/-- **Clause 1.** `D` is determined by every product-generating latent. -/
theorem productH_generator_determines_dLabelH (nu : Omega A → ℝ) (x₀ : PosSupportH nu)
    (G : Generator (ProductAllowedH (A := A)) nu) :
    ∃ ct : Fin G.n → DLabelH nu, ∀ t x, G.w t * G.Q t x ≠ 0 → dLabelH nu x₀ x = ct t := by
  classical
  have hpos : ∀ t, ∃ x, 0 < G.Q t x := by
    intro t
    by_contra! h
    have hz : (∑ x, G.Q t x) ≤ 0 := Finset.sum_nonpos fun x _ => h x
    rw [G.Q_total] at hz
    norm_num at hz
  choose z hz using hpos
  refine ⟨fun t => dLabelH nu x₀ (z t), ?_⟩
  intro t x htx
  have hw : 0 < G.w t := by
    by_contra! h
    have he := le_antisymm h (G.w_nonneg t)
    simp [he] at htx
  have hQx : 0 < G.Q t x := by
    by_contra! h
    have he := le_antisymm h (G.Q_nonneg t x)
    simp [he] at htx
  have hn := generatorH_support_positive nu G t hw
  have key : ∀ S : Finset ι, dLabelH nu x₀ x = dLabelH nu x₀ (hybridH S (z t) x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [hybridH_empty]
    | @insert i S hi ih =>
      rw [ih]
      apply dLabelH_edge nu x₀
        (hn _ (productH_positive_hybrid _ (G.Q_allowed t) S (z t) x (hz t) hQx))
        (hn _ (productH_positive_hybrid _ (G.Q_allowed t) (insert i S) (z t) x (hz t) hQx))
      exact oneDiffH_of_off i (fun j hj => by simp [hybridH, Finset.mem_insert, hj])
  have h := key univ
  rwa [hybridH_univ] at h

/-- Coordinate laws of the uniform law on `{x, y}` when `x, y` differ only at `i`. -/
noncomputable def pairPH (i : ι) (x y : Omega A) : ∀ j, A j → ℝ := fun j a =>
  if j = i then (if a = x j then 1 / 2 else 0) + (if a = y j then 1 / 2 else 0)
  else (if a = x j then 1 else 0)

theorem pairPH_allowed (i : ι) (x y : Omega A) :
    (∀ j a, 0 ≤ pairPH i x y j a) ∧ (∀ j, ∑ a, pairPH i x y j a = 1) := by
  refine ⟨fun j a => ?_, fun j => ?_⟩
  · simp only [pairPH]
    split_ifs <;> norm_num
  · simp only [pairPH]
    by_cases hj : j = i
    · simp only [if_pos hj]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      norm_num
    · simp only [if_neg hj]
      rw [Finset.sum_ite_eq']
      simp

theorem prodH_pairPH (i : ι) (x y : Omega A) (hi : x i ≠ y i)
    (hoff : ∀ j, j ≠ i → x j = y j) (v : Omega A) :
    prodH (pairPH i x y) v = (if v = x then 1 / 2 else 0) + (if v = y then 1 / 2 else 0) := by
  have hsplit : prodH (pairPH i x y) v =
      pairPH i x y i (v i) * ∏ j ∈ univ.erase i, pairPH i x y j (v j) :=
    (Finset.mul_prod_erase univ (fun j => pairPH i x y j (v j)) (Finset.mem_univ i)).symm
  have hP : pairPH i x y i (v i) =
      (if v i = x i then 1 / 2 else 0) + (if v i = y i then 1 / 2 else 0) := by
    simp [pairPH]
  rw [hsplit, hP]
  by_cases hoffv : ∀ j ∈ univ.erase i, v j = x j
  · have hone : ∏ j ∈ univ.erase i, pairPH i x y j (v j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [pairPH, hji, hoffv j hj]
    rw [hone, mul_one]
    have hvx_of : v i = x i → v = x := fun hvx => funext fun j => by
      by_cases hj : j = i
      · subst hj
        exact hvx
      · exact hoffv j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hvy_of : v i = y i → v = y := fun hvy => funext fun j => by
      by_cases hj : j = i
      · subst hj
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
    have hzero : ∏ j ∈ univ.erase i, pairPH i x y j (v j) = 0 :=
      Finset.prod_eq_zero hj (by simp [pairPH, hji, hvj])
    have hnx : ¬ v = x := fun h => hvj (congrFun h j)
    have hny : ¬ v = y := fun h => hvj ((congrFun h j).trans (hoff j hji).symm)
    rw [hzero, mul_zero, if_neg hnx, if_neg hny, add_zero]

/-- **Clause 2 (maximality).** Every statistic of `X` determined by every
product-generating latent factors through `D` on the support. -/
theorem dLabelH_maximal {L : Type} (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (hnu1 : ∑ x, nu x = 1) (x₀ : PosSupportH nu) (f : Omega A → L)
    (hf : ∀ G : Generator (ProductAllowedH (A := A)) nu, ∃ ct : Fin G.n → L,
      ∀ t x, G.w t * G.Q t x ≠ 0 → f x = ct t) :
    ∃ F : DLabelH nu → L, ∀ x, 0 < nu x → F (dLabelH nu x₀ x) = f x := by
  classical
  have hedge : ∀ x y : PosSupportH nu, OneDiffH x.val y.val → f x.val = f y.val := by
    intro x y hxy
    by_cases hne : x.val = y.val
    · rw [hne]
    obtain ⟨i, hi, hoff⟩ := oneDiffH_unique hxy hne
    set m : ℝ := min (nu x.val) (nu y.val) with hm
    have hm0 : 0 < m := lt_min x.property y.property
    have hu := prodH_pairPH i x.val y.val hi hoff
    have hmu : ∀ z, m * prodH (pairPH i x.val y.val) z ≤ nu z := by
      intro z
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
    let w : Option (Omega A) → ℝ := fun o => match o with
      | none => m
      | some z => nu z - m * prodH (pairPH i x.val y.val) z
    let Q : Option (Omega A) → Omega A → ℝ := fun o => match o with
      | none => prodH (pairPH i x.val y.val)
      | some z => prodH (pointPH z)
    have hw0 : ∀ o, 0 ≤ w o := by
      intro o
      cases o with
      | none => exact hm0.le
      | some z => exact sub_nonneg.mpr (hmu z)
    have hu1 : ∑ z, prodH (pairPH i x.val y.val) z = 1 :=
      prodH_total _ (pairPH_allowed i x.val y.val).2
    have hw1 : ∑ o, w o = 1 := by
      rw [Fintype.sum_option]
      show m + ∑ z, (nu z - m * prodH (pairPH i x.val y.val) z) = 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hu1, hnu1]
      ring
    have hQ0 : ∀ o z, 0 ≤ Q o z := by
      intro o z
      cases o with
      | none => exact Finset.prod_nonneg fun j _ => (pairPH_allowed i x.val y.val).1 j (z j)
      | some p => exact Finset.prod_nonneg fun j _ => (pointPH_allowed p).1 j (z j)
    have hQ1 : ∀ o, ∑ z, Q o z = 1 := by
      intro o
      cases o with
      | none => exact hu1
      | some p => exact prodH_total _ (pointPH_allowed p).2
    have hA : ∀ o, ProductAllowedH (Q o) := by
      intro o
      cases o with
      | none => exact ⟨_, (pairPH_allowed i x.val y.val).1, (pairPH_allowed i x.val y.val).2, rfl⟩
      | some p => exact ⟨_, (pointPH_allowed p).1, (pointPH_allowed p).2, rfl⟩
    have hout : mixture w Q = nu := by
      funext v
      unfold mixture
      rw [Fintype.sum_option]
      show m * prodH (pairPH i x.val y.val) v +
          ∑ z, (nu z - m * prodH (pairPH i x.val y.val) z) * prodH (pointPH z) v = nu v
      simp only [prodH_pointPH]
      have hs : ∑ z, (nu z - m * prodH (pairPH i x.val y.val) z) *
          (if v = z then (1 : ℝ) else 0) = nu v - m * prodH (pairPH i x.val y.val) v := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
      rw [hs]
      ring
    let e := Fintype.equivFin (Option (Omega A))
    let G : Generator (ProductAllowedH (A := A)) nu :=
      { n := Fintype.card (Option (Omega A))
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
    have hx2 : prodH (pairPH i x.val y.val) x.val = 1 / 2 := by rw [hu]; simp [hne]
    have hy2 : prodH (pairPH i x.val y.val) y.val = 1 / 2 := by
      rw [hu]
      have hyx : y.val ≠ x.val := fun h => hne h.symm
      simp [hyx]
    have hGx : G.w (e none) * G.Q (e none) x.val ≠ 0 := by
      show w (e.symm (e none)) * Q (e.symm (e none)) x.val ≠ 0
      rw [Equiv.symm_apply_apply]
      show m * prodH (pairPH i x.val y.val) x.val ≠ 0
      rw [hx2]
      exact mul_ne_zero hm0.ne' (by norm_num)
    have hGy : G.w (e none) * G.Q (e none) y.val ≠ 0 := by
      show w (e.symm (e none)) * Q (e.symm (e none)) y.val ≠ 0
      rw [Equiv.symm_apply_apply]
      show m * prodH (pairPH i x.val y.val) y.val ≠ 0
      rw [hy2]
      exact mul_ne_zero hm0.ne' (by norm_num)
    exact (hct _ _ hGx).trans (hct _ _ hGy).symm
  have hpath : ∀ x y : PosSupportH nu, HamPathH nu x y → f x.val = f y.val := by
    intro x y h
    induction h with
    | refl x => rfl
    | edge x y h => exact hedge x y h
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  let F : DLabelH nu → L := Quotient.lift (fun x : PosSupportH nu => f x.val)
    (fun x y h => hpath x y h)
  refine ⟨F, ?_⟩
  intro x hx
  rw [dLabelH_on_support nu x₀ x hx]
  rfl

/-- **Clause 3.** `C_W(ν) = H(D) + Σ_d Pr(D = d) C_W(ν | D = d)` (nats). -/
theorem wynerH_support_core_split (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (hnu1 : ∑ x, nu x = 1) (x₀ : PosSupportH nu) :
    wynerH nu = entropy (sliceMass (dLabelH nu x₀) nu) +
      ∑ k, sliceMass (dLabelH nu x₀) nu k * wynerH (conditionalMass (dLabelH nu x₀) nu k) := by
  classical
  have hk := dLabelH_positive_mass nu hnu x₀
  have hex (k : DLabelH nu) :
      ∃ G : Generator (ProductAllowedH (A := A)) (conditionalMass (dLabelH nu x₀) nu k),
        ∀ H : Generator (ProductAllowedH (A := A)) (conditionalMass (dLabelH nu x₀) nu k),
          G.cost ≤ H.cost :=
    wynerH_generator_exists _ (conditional_nonneg (dLabelH nu x₀) nu hnu k)
      (conditional_total (dLabelH nu x₀) nu k (hk k).ne')
  choose G hG using hex
  have h := optimized_component_minimum (ProductAllowedH (A := A)) nu (dLabelH nu x₀) hnu hnu1 hk
    (productH_generator_determines_dLabelH nu x₀) G hG
  have he (k : DLabelH nu) := wynerH_minimum_cost _ (G k) (hG k)
  unfold wynerH
  rw [h.csInf_eq]
  change entropy (sliceMass (dLabelH nu x₀) nu) + ∑ k, sliceMass (dLabelH nu x₀) nu k * (G k).cost =
    entropy (sliceMass (dLabelH nu x₀) nu) +
      ∑ k, sliceMass (dLabelH nu x₀) nu k * wynerH (conditionalMass (dLabelH nu x₀) nu k)
  simp only [he]

theorem conditionalH_pos_iff (nu : Omega A → ℝ) (x₀ : PosSupportH nu) (hnu : ∀ x, 0 ≤ nu x)
    (k : DLabelH nu) (x : Omega A) :
    0 < conditionalMass (dLabelH nu x₀) nu k x ↔ dLabelH nu x₀ x = k ∧ 0 < nu x := by
  have hs := dLabelH_positive_mass nu hnu x₀ k
  unfold conditionalMass
  constructor
  · intro h
    by_cases hx : dLabelH nu x₀ x = k
    · rw [if_pos hx] at h
      exact ⟨hx, (div_pos_iff_of_pos_right hs).mp h⟩
    · rw [if_neg hx, zero_div] at h
      exact absurd h (lt_irrefl 0)
  · rintro ⟨hx, hpos⟩
    rw [if_pos hx]
    exact div_pos hpos hs

/-- **Clause 4.** Each conditional component law has trivial Gács–Körner common part
across every cut `S ⊔ Sᶜ`: any two agreeing cut-local statistics (one depending only on
the `S` coordinates, the other only on the rest) are constant on the component. -/
theorem componentH_cut_common_trivial {L : Type} (nu : Omega A → ℝ) (hnu : ∀ x, 0 ≤ nu x)
    (x₀ : PosSupportH nu) (k : DLabelH nu) (S : Finset ι) (f g : Omega A → L)
    (hf : ∀ x y : Omega A, (∀ i ∈ S, x i = y i) → f x = f y)
    (hg : ∀ x y : Omega A, (∀ i, i ∉ S → x i = y i) → g x = g y)
    (hfg : ∀ x, 0 < conditionalMass (dLabelH nu x₀) nu k x → f x = g x)
    (x y : Omega A) (hx : 0 < conditionalMass (dLabelH nu x₀) nu k x)
    (hy : 0 < conditionalMass (dLabelH nu x₀) nu k y) : f x = f y := by
  classical
  have lift : ∀ a : PosSupportH nu, dLabelH nu x₀ a.val = k →
      0 < conditionalMass (dLabelH nu x₀) nu k a.val :=
    fun a ha => (conditionalH_pos_iff nu x₀ hnu k a.val).mpr ⟨ha, a.property⟩
  have hclass : ∀ a b : PosSupportH nu, HamPathH nu a b →
      dLabelH nu x₀ a.val = dLabelH nu x₀ b.val := by
    intro a b hab
    rw [dLabelH_on_support nu x₀ a.val a.property, dLabelH_on_support nu x₀ b.val b.property]
    exact Quotient.sound hab
  have transfer : ∀ a b : PosSupportH nu, HamPathH nu a b →
      dLabelH nu x₀ a.val = k → f a.val = f b.val := by
    intro a b hab
    induction hab with
    | refl a => intro _; rfl
    | edge a b h =>
      intro ha
      have hb : dLabelH nu x₀ b.val = k :=
        (hclass a b (HamPathH.edge a b h)).symm.trans ha
      by_cases hS : ∀ j ∈ S, a.val j = b.val j
      · exact hf _ _ hS
      · push_neg at hS
        obtain ⟨j, hjS, hj⟩ := hS
        have hne : a.val ≠ b.val := fun e => hj (congrFun e j)
        obtain ⟨i, _, hoff⟩ := oneDiffH_unique h hne
        have hji : j = i := by
          by_contra hji
          exact hj (hoff j hji)
        have hoffS : ∀ l, l ∉ S → a.val l = b.val l := by
          intro l hl
          have hli : l ≠ i := by
            intro e
            apply hl
            rw [e, ← hji]
            exact hjS
          exact hoff l hli
        calc f a.val = g a.val := hfg _ (lift a ha)
          _ = g b.val := hg _ _ hoffS
          _ = f b.val := (hfg _ (lift b hb)).symm
    | @symm a b hab ih =>
      intro hb
      exact (ih ((hclass a b hab).trans hb)).symm
    | @trans a b c hab hbc ih ih' =>
      intro ha
      have hb : dLabelH nu x₀ b.val = k := (hclass a b hab).symm.trans ha
      exact (ih ha).trans (ih' hb)
  have hx' := (conditionalH_pos_iff nu x₀ hnu k x).mp hx
  have hy' := (conditionalH_pos_iff nu x₀ hnu k y).mp hy
  have hpath : HamPathH nu ⟨x, hx'.2⟩ ⟨y, hy'.2⟩ := by
    have he : Quotient.mk (hamSetoidH nu) ⟨x, hx'.2⟩ = Quotient.mk (hamSetoidH nu) ⟨y, hy'.2⟩ := by
      rw [← dLabelH_on_support nu x₀ x hx'.2, ← dLabelH_on_support nu x₀ y hy'.2, hx'.1, hy'.1]
    exact Quotient.exact he
  exact transfer _ _ hpath hx'.1

/-- **Clause 5.** Theorem 7.2(e) with `D` in place of `K` (fixed generator); the per-read
version is `read_component_info_split` with the same coarsening `ct`. -/
theorem supportH_core_fixed_split (nu : Omega A → ℝ) (x₀ : PosSupportH nu)
    (G : Generator (ProductAllowedH (A := A)) nu) :
    ∃ ct : Fin G.n → DLabelH nu,
      (∀ t x, G.w t * G.Q t x ≠ 0 → dLabelH nu x₀ x = ct t) ∧
      G.cost = entropy (sliceMass ct G.w) +
        ∑ k, sliceMass ct G.w k * generatorInfo (conditionalMass ct G.w k) G.Q := by
  classical
  obtain ⟨ct, hct⟩ := productH_generator_determines_dLabelH nu x₀ G
  exact ⟨ct, hct, fixed_generator_component_split (dLabelH nu x₀) ct G.w G.Q
    G.w_nonneg G.Q_nonneg G.Q_total hct⟩

end Nightfall.GEv6.Het
