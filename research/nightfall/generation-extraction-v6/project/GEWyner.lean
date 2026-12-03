import GEOptimize
import Route1WynerGeneral

/-! Section 7.2(g): connect finite generator optimization to the existing
Route 1 definition of multivariate Wyner information. The compact convex
hull proof produces actual finite minimizing generators. The cut proof
uses positive product support and an explicit hybrid of the coordinates.

The label is supplied as two agreeing cut-local maps. Identifying its
maximal choice with the canonical GK support graph is a separate lemma. -/
namespace Nightfall.GEv6
open Finset Real
open Nightfall.Route1Polylog
open Nightfall.ProductSpace.Mixture
open Nightfall.ProductSpace.Transfer

section Attainment
variable {X : Type} [Fintype X]

/-- Compact allowed probability laws admit a finite information minimizer
for every source with at least one admissible finite generator. -/
theorem compact_generator_minimum
    (S : Set (X → ℝ)) (hS : IsCompact S)
    (hprob : ∀ p ∈ S, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1)
    (nu : X → ℝ) (G₀ : Generator (fun p => p ∈ S) nu) :
    ∃ G : Generator (fun p => p ∈ S) nu,
      ∀ H : Generator (fun p => p ∈ S) nu, G.cost ≤ H.cost := by
  classical
  let E := (X → ℝ) × ℝ
  let F : (X → ℝ) → E := fun p => (p, entropy p)
  have hEnt : Continuous (entropy : (X → ℝ) → ℝ) := by
    unfold entropy
    exact continuous_finsetSum _ (fun x _ => Real.continuous_negMulLog.comp (continuous_apply x))
  have hF : Continuous F := continuous_id.prodMk hEnt
  let hull : Set E := convexHull ℝ (F '' S)
  have hhull : IsCompact hull :=
    isCompact_convexHull_of_isCompact (hS.image hF)
  let fiber : Set E := hull ∩ {z | z.1 = nu}
  have hfiber : IsCompact fiber := hhull.inter_right (isClosed_eq continuous_fst continuous_const)
  have hpair {T : Type} [Fintype T] (w : T → ℝ) (Q : T → X → ℝ) :
      (∑ t, w t • F (Q t)) =
        (mixture w Q, ∑ t, w t * entropy (Q t)) := by
    apply Prod.ext
    · calc
        (∑ t, w t • F (Q t)).1 = ∑ t, (w t • F (Q t)).1 :=
          map_sum (ContinuousLinearMap.fst ℝ (X → ℝ) ℝ) _ _
        _ = mixture w Q := by
          funext x
          rw [Finset.sum_apply]
          rfl
    · calc
        (∑ t, w t • F (Q t)).2 = ∑ t, (w t • F (Q t)).2 :=
          map_sum (ContinuousLinearMap.snd ℝ (X → ℝ) ℝ) _ _
        _ = _ := rfl
  have hpoint (G : Generator (fun p => p ∈ S) nu) :
      (nu, ∑ t, G.w t * entropy (G.Q t)) ∈ fiber := by
    have hmem : (∑ t, G.w t • F (G.Q t)) ∈ hull := by
      exact (convex_convexHull ℝ (F '' S)).sum_mem
        (fun t _ => G.w_nonneg t) G.w_total
        (fun t _ => subset_convexHull ℝ _ ⟨G.Q t, G.Q_allowed t, rfl⟩)
    rw [hpair, G.output] at hmem
    exact ⟨hmem, rfl⟩
  have hne : fiber.Nonempty := ⟨_, hpoint G₀⟩
  obtain ⟨best, hb, hmax⟩ :=
    hfiber.exists_isMaxOn hne (continuous_snd : Continuous (fun z : E => z.2)).continuousOn
  have hh : best ∈ convexHull ℝ (F '' S) := hb.1
  obtain ⟨T, _, w, z, hw0, hw1, hz, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hh
  have hqex : ∀ t, ∃ p ∈ S, F p = z t := fun t => hz t
  choose Q hQ hFQ using hqex
  have hs : (∑ t, w t • F (Q t)) = best := by
    simpa only [hFQ] using hsum
  rw [hpair] at hs
  have hout : mixture w Q = nu := (congrArg Prod.fst hs).trans hb.2
  have hbest : (∑ t, w t * entropy (Q t)) = best.2 := congrArg Prod.snd hs
  obtain ⟨G, hG⟩ := finite_generator_of_mixture (fun p => p ∈ S) nu w Q
    hw0 hw1 (fun t => (hprob (Q t) (hQ t)).1)
    (fun t => (hprob (Q t) (hQ t)).2) hQ hout
  refine ⟨G, ?_⟩
  intro H
  have hmaxH := hmax (hpoint H)
  change (∑ t, H.w t * entropy (H.Q t)) ≤ best.2 at hmaxH
  rw [hG]
  unfold Generator.cost
  unfold generatorInfo
  rw [hout, H.output, hbest]
  linarith

end Attainment

section Product
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]

def ProductAllowed (q : (ι → α) → ℝ) : Prop :=
  ∃ P : ι → α → ℝ, (∀ i a, 0 ≤ P i a) ∧
    (∀ i, ∑ a, P i a = 1) ∧ q = prodMass P

theorem product_allowed_prob (q : (ι → α) → ℝ) (hq : ProductAllowed q) :
    (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 := by
  obtain ⟨P, hP0, hP1, rfl⟩ := hq
  refine ⟨?_, prodMass_total P hP1⟩
  intro x
  unfold prodMass
  exact Finset.prod_nonneg fun i _ => hP0 i (x i)

theorem product_allowed_compact :
    IsCompact {q : (ι → α) → ℝ | ProductAllowed q} := by
  have hcont : Continuous (fun θ : LawSpace ι α => prodMass θ.1) :=
    continuous_pi fun x => continuous_prodMass_law x
  have he : {q : (ι → α) → ℝ | ProductAllowed q} =
      Set.range (fun θ : LawSpace ι α => prodMass θ.1) := by
    ext q
    constructor
    · rintro ⟨P, hP0, hP1, rfl⟩
      exact ⟨⟨P, hP0, hP1⟩, rfl⟩
    · rintro ⟨P, rfl⟩
      exact ⟨P.1, P.2.1, P.2.2, rfl⟩
  rw [he]
  exact isCompact_range hcont

/-- The allowed-law generator model agrees with the already formalized
Route 1 finite-latent Wyner objective, not a newly defined proxy. -/
theorem generator_values_eq_wyner (nu : (ι → α) → ℝ) :
    {v : ℝ | ∃ G : Generator ProductAllowed nu, G.cost = v} = wynerSet nu := by
  classical
  ext v
  constructor
  · rintro ⟨G, rfl⟩
    have hp : ∀ t, ∃ P : ι → α → ℝ, (∀ i a, 0 ≤ P i a) ∧
        (∀ i, ∑ a, P i a = 1) ∧ G.Q t = prodMass P := G.Q_allowed
    choose P hP0 hP1 hPQ using hp
    refine ⟨G.n, G.w, P, G.w_nonneg, G.w_total, hP0, hP1, ?_, ?_⟩
    · intro x
      have he := congrFun G.output x
      unfold mixture at he
      simpa only [hPQ] using he.symm
    · rw [mutInfo_eq P hP1 G.w G.w_total]
      unfold Generator.cost generatorInfo entropy Hent mixture
      simp only [hPQ]
  · rintro ⟨n, w, P, hw0, hw1, hP0, hP1, hnu, rfl⟩
    let Q : Fin n → (ι → α) → ℝ := fun t => prodMass (P t)
    have hA : ∀ t, ProductAllowed (Q t) := fun t => ⟨P t, hP0 t, hP1 t, rfl⟩
    let G : Generator ProductAllowed nu :=
      { n := n
        w := w
        Q := Q
        w_nonneg := hw0
        w_total := hw1
        Q_nonneg := fun t => (product_allowed_prob (Q t) (hA t)).1
        Q_total := fun t => (product_allowed_prob (Q t) (hA t)).2
        Q_allowed := hA
        output := funext fun x => (hnu x).symm }
    refine ⟨G, ?_⟩
    change generatorInfo w Q = mutInfo P w
    rw [mutInfo_eq P hP1 w hw1]
    rfl

theorem wyner_generator_exists (nu : (ι → α) → ℝ)
    (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1) :
    ∃ G : Generator ProductAllowed nu, ∀ H : Generator ProductAllowed nu, G.cost ≤ H.cost := by
  obtain ⟨v, hv⟩ := wynerSet_nonempty nu hnu hnu1
  rw [← generator_values_eq_wyner nu] at hv
  obtain ⟨G₀, _⟩ := hv
  exact compact_generator_minimum _ product_allowed_compact
    (fun q hq => product_allowed_prob q hq) nu G₀

theorem wyner_minimum_cost (nu : (ι → α) → ℝ) (G : Generator ProductAllowed nu)
    (hmin : ∀ H : Generator ProductAllowed nu, G.cost ≤ H.cost) :
    wynerCI nu = G.cost := by
  unfold wynerCI
  rw [← generator_values_eq_wyner nu]
  have hleast : IsLeast {v : ℝ | ∃ H : Generator ProductAllowed nu, H.cost = v} G.cost := by
    refine ⟨⟨G, rfl⟩, ?_⟩
    rintro v ⟨H, rfl⟩
    exact hmin H
  exact hleast.csInf_eq

def hybrid (A : Finset ι) (x y : ι → α) : ι → α :=
  fun i => if i ∈ A then x i else y i

theorem product_positive_hybrid (Q : (ι → α) → ℝ)
    (hQ : ProductAllowed Q) (A : Finset ι) (x y : ι → α)
    (hx : 0 < Q x) (hy : 0 < Q y) : 0 < Q (hybrid A x y) := by
  obtain ⟨P, hP0, _, rfl⟩ := hQ
  have hfactor (z : ι → α) (hz : 0 < prodMass P z) (i : ι) : 0 < P i (z i) := by
    by_contra! h
    have hzero := le_antisymm h (hP0 i (z i))
    unfold prodMass at hz
    have hz' : (∏ j, P j (z j)) = 0 :=
      Finset.prod_eq_zero (mem_univ i) hzero
    rw [hz'] at hz
    exact (lt_irrefl 0) hz
  unfold prodMass
  apply Finset.prod_pos
  intro i _
  unfold hybrid
  split
  · exact hfactor x hx i
  · exact hfactor y hy i

/-- Every positive latent in a product generator determines any pair of
agreeing cut-local labels. This discharges the support condition used in
the optimized component assembly. -/
theorem product_generator_cut_common {K : Type} (nu : (ι → α) → ℝ)
    (A : Finset ι) (c d : (ι → α) → K)
    (hc : ∀ x y, (∀ i ∈ A, x i = y i) → c x = c y)
    (hd : ∀ x y, (∀ i, i ∉ A → x i = y i) → d x = d y)
    (hcd : ∀ x, 0 < nu x → c x = d x)
    (G : Generator ProductAllowed nu) :
    ∃ ct : Fin G.n → K, ∀ t x, G.w t * G.Q t x ≠ 0 → c x = ct t := by
  classical
  have hpos : ∀ t, ∃ x, 0 < G.Q t x := by
    intro t
    by_contra! h
    have hz : (∑ x, G.Q t x) ≤ 0 := Finset.sum_nonpos fun x _ => h x
    rw [G.Q_total] at hz
    norm_num at hz
  choose x₀ hx₀ using hpos
  refine ⟨fun t => c (x₀ t), ?_⟩
  intro t x htx
  have hw : 0 < G.w t := by
    by_contra! h
    have he := le_antisymm h (G.w_nonneg t)
    simp [he] at htx
  have hQx : 0 < G.Q t x := by
    by_contra! h
    have he := le_antisymm h (G.Q_nonneg t x)
    simp [he] at htx
  have hn (z : ι → α) (hz : 0 < G.Q t z) : 0 < nu z := by
    have hle : G.w t * G.Q t z ≤ ∑ s, G.w s * G.Q s z :=
      Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s z)) (mem_univ t)
    have he := congrFun G.output z
    unfold mixture at he
    rw [← he]
    exact (mul_pos hw hz).trans_le hle
  let y := hybrid A x (x₀ t)
  have hy : 0 < G.Q t y := product_positive_hybrid (G.Q t) (G.Q_allowed t) A x (x₀ t) hQx (hx₀ t)
  calc
    c x = c y := hc x y (fun i hi => by simp [y, hybrid, hi])
    _ = d y := hcd y (hn y hy)
    _ = d (x₀ t) := hd y (x₀ t) (fun i hi => by simp [y, hybrid, hi])
    _ = c (x₀ t) := (hcd (x₀ t) (hn (x₀ t) (hx₀ t))).symm

/-- Optimized multivariate Wyner decomposition for any finite common label
of a cut, including the maximal GK label when supplied by the support-graph
construction. This theorem uses the original Route 1 Wyner definition,
not an assumed optimization value. Only positive-mass labels are indexed. -/
theorem wyner_cut_decomposition {K : Type} [Fintype K] [DecidableEq K]
    (nu : (ι → α) → ℝ) (hnu : ∀ x, 0 ≤ nu x) (hnu1 : ∑ x, nu x = 1)
    (A : Finset ι) (c d : (ι → α) → K)
    (hc : ∀ x y, (∀ i ∈ A, x i = y i) → c x = c y)
    (hd : ∀ x y, (∀ i, i ∉ A → x i = y i) → d x = d y)
    (hcd : ∀ x, 0 < nu x → c x = d x)
    (hk : ∀ k, 0 < sliceMass c nu k) :
    wynerCI nu = entropy (sliceMass c nu) +
      ∑ k, sliceMass c nu k * wynerCI (conditionalMass c nu k) := by
  classical
  have hex (k : K) : ∃ G : Generator ProductAllowed (conditionalMass c nu k),
      ∀ H : Generator ProductAllowed (conditionalMass c nu k), G.cost ≤ H.cost :=
    wyner_generator_exists _ (conditional_nonneg c nu hnu k) (conditional_total c nu k (hk k).ne')
  choose G hG using hex
  have h := optimized_component_minimum ProductAllowed nu c hnu hnu1 hk
    (product_generator_cut_common nu A c d hc hd hcd) G hG
  have he (k : K) := wyner_minimum_cost _ (G k) (hG k)
  unfold wynerCI
  rw [← generator_values_eq_wyner nu, h.csInf_eq]
  change entropy (sliceMass c nu) + ∑ k, sliceMass c nu k * (G k).cost =
    entropy (sliceMass c nu) + ∑ k, sliceMass c nu k * wynerCI (conditionalMass c nu k)
  simp only [he]

end Product
end Nightfall.GEv6
