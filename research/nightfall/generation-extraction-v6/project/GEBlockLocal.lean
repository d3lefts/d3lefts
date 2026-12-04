import GERegroup

/-! Corollary 3.3 (`cor:blocklocal`): block-local correlation.

Original coordinates are indexed by `P × C`: block `p` holds the coordinates `(p, c)`. For the
manuscript's pairs, `C = Bool` and side `false` is `X_{2i-1}`. All Wyner quantities are the Section 7
definition `wynerH` in nats. On constant alphabets it equals Route 1 `wynerCI`
(`wynerH_const_eq_wynerCI`). The Gacs–Korner part across a cut `A` is the entropy of the
canonical cut-component label, `entropy (sliceMass (sideLabel ν A A x₀) ν)` (`GEGK`).

* `wynerH_blockProdLaw_ge`: for independent blocks, every product latent pays at least the sum
  of the block Wyner informations. `wynerH_iid`: the two sides are equal for i.i.d. blocks.
* `dupFamily_wyner`, `dupFamily_gk`: duplicated independent fair bits have
  `C_W = C_GK = m · log 2` (one bit per pair) across the odd–even cut.
* `dsbsFamily_wyner`, `dsbsFamily_gk`: independent doubly symmetric pairs have
  `C_W = m · C_W(DSBS)` and `C_GK = 0`.
* `wynerH_pairs_zero`, `pairs_simulation`: pairing gives `C_W^B = 0`, so Proposition 3.2
  simulates with at most `|C| · n` original reads at any `s > 0`, independent of the number of
  pairs. -/
namespace Nightfall.GEv6.BlockLocal
open Finset Real Function
open Nightfall.GEv6.Het
open Nightfall.GEv6.Regroup

/-! ### Generator cost is nonnegative -/
section Cost
variable {X T : Type} [Fintype X] [Fintype T]

theorem entropy_mixture_ge (w : T → ℝ) (Q : T → X → ℝ) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∑ t, w t = 1) (hQ0 : ∀ t x, 0 ≤ Q t x) :
    ∑ t, w t * entropy (Q t) ≤ entropy (mixture w Q) := by
  unfold entropy mixture
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := w) (p := fun t => Q t x)
    (fun t _ => hw0 t) hw1 (fun t _ => Set.mem_Ici.mpr (hQ0 t x))
  simpa [smul_eq_mul] using h

theorem generatorInfo_nonneg (w : T → ℝ) (Q : T → X → ℝ) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∑ t, w t = 1) (hQ0 : ∀ t x, 0 ≤ Q t x) : 0 ≤ generatorInfo w Q := by
  unfold generatorInfo
  linarith [entropy_mixture_ge w Q hw0 hw1 hQ0]

end Cost

/-! ### Wyner information: bounds, product laws, edge-free supports -/
section Het
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem generator_cost_nonneg {nu : Omega A → ℝ}
    (G : Generator (ProductAllowedH (A := A)) nu) : 0 ≤ G.cost :=
  generatorInfo_nonneg G.w G.Q G.w_nonneg G.w_total G.Q_nonneg

theorem wynerH_le_cost (nu : Omega A → ℝ) (h0 : ∀ x, 0 ≤ nu x) (h1 : ∑ x, nu x = 1)
    (G : Generator (ProductAllowedH (A := A)) nu) : wynerH nu ≤ G.cost := by
  obtain ⟨Gm, hm⟩ := wynerH_generator_exists nu h0 h1
  rw [wynerH_minimum_cost nu Gm hm]
  exact hm G

theorem wynerH_nonneg (nu : Omega A → ℝ) (h0 : ∀ x, 0 ≤ nu x) (h1 : ∑ x, nu x = 1) :
    0 ≤ wynerH nu := by
  obtain ⟨Gm, hm⟩ := wynerH_generator_exists nu h0 h1
  rw [wynerH_minimum_cost nu Gm hm]
  exact generator_cost_nonneg Gm

/-- A product law has zero multivariate Wyner information. -/
theorem wynerH_product_zero (nu : Omega A → ℝ) (hnu : ProductAllowedH nu) : wynerH nu = 0 := by
  obtain ⟨h0, h1⟩ := productH_prob nu hnu
  have hmix : mixture (fun _ : Fin 1 => (1 : ℝ)) (fun _ => nu) = nu := by
    funext x
    simp [mixture]
  let G : Generator (ProductAllowedH (A := A)) nu :=
    { n := 1, w := fun _ => 1, Q := fun _ => nu, w_nonneg := fun _ => zero_le_one,
      w_total := by simp, Q_nonneg := fun _ => h0, Q_total := fun _ => h1,
      Q_allowed := fun _ => hnu, output := hmix }
  have hG : G.cost = 0 := by
    show generatorInfo (fun _ : Fin 1 => (1 : ℝ)) (fun _ => nu) = 0
    unfold generatorInfo
    rw [hmix]
    simp
  exact le_antisymm ((wynerH_le_cost nu h0 h1 G).trans hG.le) (wynerH_nonneg nu h0 h1)

theorem prodH_update_pos {P : ∀ j, A j → ℝ} (hP0 : ∀ j a, 0 ≤ P j a) {x : Omega A}
    (hx : 0 < prodH P x) (j : ι) {a : A j} (ha : 0 < P j a) :
    0 < prodH P (Function.update x j a) := by
  unfold prodH at hx ⊢
  apply Finset.prod_pos
  intro k _
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self]
    exact ha
  · rw [Function.update_of_ne hk]
    have hne : P k (x k) ≠ 0 := fun h0 => by
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0] at hx
      exact lt_irrefl 0 hx
    exact lt_of_le_of_ne (hP0 k (x k)) (Ne.symm hne)

/-- If no positive atom has a positive neighbour differing in exactly one coordinate, every
positive-weight product component is a point mass, so `C_W(ν) = H(ν)`. -/
theorem wynerH_eq_entropy_of_no_edge (nu : Omega A → ℝ) (h0 : ∀ x, 0 ≤ nu x)
    (h1 : ∑ x, nu x = 1)
    (hedge : ∀ (x : Omega A) (j : ι) (a : A j), 0 < nu x →
      0 < nu (Function.update x j a) → a = x j) :
    wynerH nu = entropy nu := by
  obtain ⟨G, hG⟩ := wynerH_generator_exists nu h0 h1
  rw [wynerH_minimum_cost nu G hG]
  show generatorInfo G.w G.Q = entropy nu
  unfold generatorInfo
  rw [G.output]
  have hzero : ∀ t, G.w t * entropy (G.Q t) = 0 := by
    intro t
    rcases (G.w_nonneg t).lt_or_eq with hw | hw
    · have hsupp : ∀ x, 0 < G.Q t x → 0 < nu x := by
        intro x hx
        rw [← G.output]
        unfold mixture
        calc 0 < G.w t * G.Q t x := mul_pos hw hx
          _ ≤ ∑ s, G.w s * G.Q s x :=
            Finset.single_le_sum (fun s _ => mul_nonneg (G.w_nonneg s) (G.Q_nonneg s x))
              (Finset.mem_univ t)
      obtain ⟨P, hP0, hP1, hQ⟩ := G.Q_allowed t
      obtain ⟨z, hz⟩ : ∃ z, 0 < G.Q t z := by
        by_contra hc
        simp only [not_exists, not_lt] at hc
        have hle : ∑ x, G.Q t x ≤ 0 := Finset.sum_nonpos fun x _ => hc x
        rw [G.Q_total t] at hle
        norm_num at hle
      have hPz : ∀ j b, 0 < P j b → b = z j := by
        intro j b hb
        have hzP : 0 < prodH P z := by
          rw [← hQ]
          exact hz
        have hu := prodH_update_pos hP0 hzP j hb
        rw [← hQ] at hu
        exact hedge z j b (hsupp z hz) (hsupp _ hu)
      have hoff : ∀ x, x ≠ z → G.Q t x = 0 := by
        intro x hx
        have hex : ∃ j, x j ≠ z j := by
          by_contra hc
          simp only [not_exists, not_not] at hc
          exact hx (funext hc)
        obtain ⟨j, hj⟩ := hex
        rw [hQ]
        unfold prodH
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rcases (hP0 j (x j)).lt_or_eq with hlt | heq
        · exact absurd (hPz j (x j) hlt) hj
        · exact heq.symm
      have hpoint : ∀ x, G.Q t x = if x = z then 1 else 0 := by
        intro x
        by_cases hx : x = z
        · rw [if_pos hx, hx]
          have h1t := G.Q_total t
          rw [Finset.sum_eq_single z (fun y _ hy => hoff y hy) (by simp)] at h1t
          exact h1t
        · rw [if_neg hx]
          exact hoff x hx
      have hent : entropy (G.Q t) = 0 := by
        unfold entropy
        simp only [hpoint]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs <;> simp
      rw [hent, mul_zero]
    · rw [← hw, zero_mul]
  simp only [hzero, Finset.sum_const_zero, sub_zero]

end Het

/-! ### Entropy of a component label -/
section Slice
variable {X K : Type} [Fintype X] [Fintype K] [DecidableEq K]

/-- A label injective on the positive support has the entropy of the law. -/
theorem entropy_sliceMass_of_inj (c : X → K) (nu : X → ℝ) (h0 : ∀ x, 0 ≤ nu x)
    (hinj : ∀ x y, 0 < nu x → 0 < nu y → c x = c y → x = y) :
    entropy (sliceMass c nu) = entropy nu := by
  classical
  unfold entropy sliceMass
  have hk : ∀ k, negMulLog (∑ x, if c x = k then nu x else 0) =
      ∑ x, if c x = k then negMulLog (nu x) else 0 := by
    intro k
    by_cases hex : ∃ x0, c x0 = k ∧ 0 < nu x0
    · obtain ⟨x0, hx0k, hx0⟩ := hex
      have hz : ∀ x, x ≠ x0 → c x = k → nu x = 0 := by
        intro x hne hck
        rcases (h0 x).lt_or_eq with h | h
        · exact absurd (hinj x x0 h hx0 (hck.trans hx0k.symm)) hne
        · exact h.symm
      have s1 : ∀ x ∈ univ, x ≠ x0 → (if c x = k then nu x else 0) = 0 := by
        intro x _ hne
        by_cases hck : c x = k
        · rw [if_pos hck, hz x hne hck]
        · rw [if_neg hck]
      have s2 : ∀ x ∈ univ, x ≠ x0 → (if c x = k then negMulLog (nu x) else 0) = 0 := by
        intro x _ hne
        by_cases hck : c x = k
        · rw [if_pos hck, hz x hne hck, negMulLog_zero]
        · rw [if_neg hck]
      rw [Finset.sum_eq_single x0 s1 (by simp), Finset.sum_eq_single x0 s2 (by simp),
        if_pos hx0k, if_pos hx0k]
    · have hz : ∀ x, c x = k → nu x = 0 := by
        intro x hck
        rcases (h0 x).lt_or_eq with h | h
        · exact absurd ⟨x, hck, h⟩ hex
        · exact h.symm
      have e1 : (∑ x, if c x = k then nu x else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_cases hck : c x = k
          · rw [if_pos hck, hz x hck]
          · rw [if_neg hck]
      have e2 : (∑ x, if c x = k then negMulLog (nu x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          by_cases hck : c x = k
          · rw [if_pos hck, hz x hck, negMulLog_zero]
          · rw [if_neg hck]
      rw [e1, e2, negMulLog_zero]
  simp only [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- A label constant on the positive support has zero entropy. -/
theorem entropy_sliceMass_of_const (c : X → K) (nu : X → ℝ) (h0 : ∀ x, 0 ≤ nu x)
    (h1 : ∑ x, nu x = 1) (k0 : K) (hc : ∀ x, 0 < nu x → c x = k0) :
    entropy (sliceMass c nu) = 0 := by
  have hs : ∀ k, sliceMass c nu k = if k = k0 then 1 else 0 := by
    intro k
    unfold sliceMass
    have hterm : ∀ x, (if c x = k then nu x else 0) = if k = k0 then nu x else 0 := by
      intro x
      rcases (h0 x).lt_or_eq with h | h
      · rw [hc x h]
        by_cases hk : k = k0
        · rw [if_pos hk.symm, if_pos hk]
        · rw [if_neg (Ne.symm hk), if_neg hk]
      · rw [← h]
        simp
    simp only [hterm]
    by_cases hk : k = k0
    · simp only [if_pos hk]
      exact h1
    · simp [hk]
  unfold entropy
  simp only [hs]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs <;> simp

end Slice

/-! ### Independent coordinate blocks -/
section Blocks
variable {P C α : Type} [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
  [Fintype α] [DecidableEq α]

/-- Independent blocks: block `p` (coordinates `(p, c)`) has law `ρ p`. -/
def blockProdLaw (ρ : P → (C → α) → ℝ) (x : P × C → α) : ℝ := ∏ p, ρ p (fun c => x (p, c))

/-- The coordinates of block `p`. -/
def pairBlockOf (p : P) (x : P × C → α) : C → α := fun c => x (p, c)

theorem sum_curry_blocks (F : (P → C → α) → ℝ) :
    ∑ x : P × C → α, F (fun p c => x (p, c)) = ∑ z, F z :=
  Fintype.sum_equiv (Equiv.curry P C α) _ _ (fun _ => rfl)

theorem sum_pi_erase_mul_blocks {Θ : Type} [Fintype Θ] [DecidableEq Θ] (F : P → Θ → ℝ)
    (p : P) (u : Θ → ℝ) :
    ∑ z : P → Θ, (∏ p' ∈ univ.erase p, F p' (z p')) * u (z p) =
      (∑ s, u s) * ∏ p' ∈ univ.erase p, ∑ s, F p' s := by
  have hH : ∀ z : P → Θ, (∏ p' ∈ univ.erase p, F p' (z p')) * u (z p) =
      ∏ p', (if p' = p then u (z p') else F p' (z p')) := by
    intro z
    rw [← Finset.mul_prod_erase univ _ (mem_univ p), if_pos rfl, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun p' hp' => (if_neg (Finset.ne_of_mem_erase hp')).symm
  rw [Finset.sum_congr rfl fun z _ => hH z,
    Nightfall.ProductSpace.RowBound.sum_prod_eq_prod_sum
      (fun p' s => if p' = p then u s else F p' s)]
  rw [← Finset.mul_prod_erase univ _ (mem_univ p)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun p' hp' =>
      Finset.sum_congr rfl fun s _ => if_neg (Finset.ne_of_mem_erase hp')

theorem negMulLog_finprod (a : P → ℝ) :
    negMulLog (∏ p, a p) = ∑ p, (∏ p' ∈ univ.erase p, a p') * negMulLog (a p) := by
  by_cases h : ∀ p, a p ≠ 0
  · simp only [Real.negMulLog]
    rw [Real.log_prod (fun p _ => h p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ p)]
    ring
  · simp only [ne_eq, not_forall, not_not] at h
    obtain ⟨q, hq⟩ := h
    rw [Finset.prod_eq_zero (mem_univ q) hq, negMulLog_zero]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpq : p = q
    · rw [hpq, hq, negMulLog_zero, mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩) hq, zero_mul]

theorem blockProdLaw_nonneg (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    (x : P × C → α) : 0 ≤ blockProdLaw ρ x :=
  Finset.prod_nonneg fun p _ => hρ0 p _

theorem blockProdLaw_total (ρ : P → (C → α) → ℝ) (hρ1 : ∀ p, ∑ y, ρ p y = 1) :
    ∑ x, blockProdLaw ρ x = 1 := by
  have h := sum_curry_blocks (P := P) (C := C) (α := α) (fun z => ∏ p, ρ p (z p))
  rw [Nightfall.ProductSpace.RowBound.sum_prod_eq_prod_sum,
    Finset.prod_eq_one (fun p _ => hρ1 p)] at h
  exact h

/-- The entropy of independent blocks is the sum of the block entropies. -/
theorem entropy_blockProdLaw (ρ : P → (C → α) → ℝ) (hρ1 : ∀ p, ∑ y, ρ p y = 1) :
    entropy (blockProdLaw ρ) = ∑ p, entropy (ρ p) := by
  unfold entropy blockProdLaw
  rw [sum_curry_blocks (P := P) (C := C) (α := α) (fun z => negMulLog (∏ p, ρ p (z p)))]
  simp only [negMulLog_finprod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_pi_erase_mul_blocks ρ p (fun s => negMulLog (ρ p s))
  rw [Finset.prod_eq_one (fun p' _ => hρ1 p'), mul_one] at h
  exact h

/-- The marginal of block `p` of independent blocks is `ρ p`. -/
theorem pushMass_pairBlockOf (ρ : P → (C → α) → ℝ) (hρ1 : ∀ p, ∑ y, ρ p y = 1) (p : P)
    (y : C → α) : pushMass (pairBlockOf p) (blockProdLaw ρ) y = ρ p y := by
  unfold pushMass pairBlockOf blockProdLaw
  refine (sum_curry_blocks (P := P) (C := C) (α := α)
    (fun z => if z p = y then ∏ p', ρ p' (z p') else 0)).trans ?_
  calc (∑ z : P → C → α, if z p = y then ∏ p', ρ p' (z p') else 0)
      = ∑ z : P → C → α, (∏ p' ∈ univ.erase p, ρ p' (z p')) *
          (if z p = y then ρ p (z p) else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z p = y
        · rw [if_pos hz, if_pos hz, ← Finset.mul_prod_erase univ _ (mem_univ p), mul_comm]
        · rw [if_neg hz, if_neg hz, mul_zero]
    _ = (∑ s, if s = y then ρ p s else 0) * ∏ p' ∈ univ.erase p, ∑ s, ρ p' s :=
        sum_pi_erase_mul_blocks ρ p (fun s => if s = y then ρ p s else 0)
    _ = ρ p y := by
        rw [Finset.prod_eq_one (fun p' _ => hρ1 p'), mul_one]
        simp

/-- **Superadditivity.** Every product latent for independent blocks pays at least the sum of
the block Wyner informations: the block marginals of its components are product generators of
the blocks, and entropies add over independent blocks. -/
theorem wynerH_blockProdLaw_ge (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    (hρ1 : ∀ p, ∑ y, ρ p y = 1) :
    ∑ p, wynerH (A := fun _ : C => α) (ρ p) ≤
      wynerH (A := fun _ : P × C => α) (blockProdLaw ρ) := by
  have h0 := blockProdLaw_nonneg ρ hρ0
  have h1 := blockProdLaw_total ρ hρ1
  obtain ⟨G, hG⟩ := wynerH_generator_exists (A := fun _ : P × C => α) (blockProdLaw ρ) h0 h1
  rw [wynerH_minimum_cost _ G hG]
  have hQA : ∀ t, ∃ R : P × C → α → ℝ, (∀ j a, 0 ≤ R j a) ∧ (∀ j, ∑ a, R j a = 1) ∧
      G.Q t = prodH (A := fun _ : P × C => α) R := fun t => G.Q_allowed t
  choose PP hPP0 hPP1 hPPQ using hQA
  let QB : P → Fin G.n → (C → α) → ℝ := fun p t =>
    prodH (A := fun _ : C => α) (fun c => PP t (p, c))
  have hQB1 : ∀ p t, ∑ y, QB p t y = 1 := fun p t =>
    prodH_total (A := fun _ : C => α) _ (fun c => hPP1 t (p, c))
  have hQt : ∀ t, G.Q t = blockProdLaw (fun p => QB p t) := by
    intro t
    funext x
    rw [hPPQ t]
    unfold prodH blockProdLaw
    exact Fintype.prod_prod_type _
  have hout : ∀ p, mixture G.w (QB p) = ρ p := by
    intro p
    funext y
    have hm := congrFun (congrArg (pushMass (pairBlockOf p)) G.output) y
    rw [pushMass_mixture, pushMass_pairBlockOf ρ hρ1] at hm
    rw [← hm]
    unfold mixture
    refine Finset.sum_congr rfl fun t _ => ?_
    show G.w t * QB p t y = G.w t * pushMass (pairBlockOf p) (G.Q t) y
    rw [hQt t, pushMass_pairBlockOf _ (fun p' => hQB1 p' t)]
  let GB : ∀ p, Generator (ProductAllowedH (A := fun _ : C => α)) (ρ p) := fun p =>
    { n := G.n, w := G.w, Q := QB p, w_nonneg := G.w_nonneg, w_total := G.w_total,
      Q_nonneg := fun t y => Finset.prod_nonneg fun c _ => hPP0 t (p, c) _,
      Q_total := hQB1 p,
      Q_allowed := fun t => ⟨fun c => PP t (p, c), fun c a => hPP0 t (p, c) a,
        fun c => hPP1 t (p, c), rfl⟩,
      output := hout p }
  have hent : ∀ t, entropy (G.Q t) = ∑ p, entropy (QB p t) := by
    intro t
    rw [hQt t, entropy_blockProdLaw _ (fun p => hQB1 p t)]
  have hcost : G.cost = ∑ p, (GB p).cost := by
    show generatorInfo G.w G.Q = ∑ p, generatorInfo G.w (QB p)
    unfold generatorInfo
    rw [G.output, entropy_blockProdLaw ρ hρ1]
    simp only [hout, hent]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hcost]
  exact Finset.sum_le_sum fun p _ => wynerH_le_cost _ (hρ0 p) (hρ1 p) (GB p)

/-- For i.i.d. blocks the product of an optimal block latent attains the sum. -/
theorem wynerH_iid_le (ρ : (C → α) → ℝ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∑ y, ρ y = 1) :
    wynerH (A := fun _ : P × C => α) (blockProdLaw (fun _ : P => ρ)) ≤
      Fintype.card P * wynerH (A := fun _ : C => α) ρ := by
  obtain ⟨G, hG⟩ := wynerH_generator_exists (A := fun _ : C => α) ρ hρ0 hρ1
  rw [wynerH_minimum_cost _ G hG]
  have hQA : ∀ t, ∃ R : C → α → ℝ, (∀ j a, 0 ≤ R j a) ∧ (∀ j, ∑ a, R j a = 1) ∧
      G.Q t = prodH (A := fun _ : C => α) R := fun t => G.Q_allowed t
  choose PP hPP0 hPP1 hPPQ using hQA
  let w : (P → Fin G.n) → ℝ := fun z => ∏ p, G.w (z p)
  let Q : (P → Fin G.n) → (P × C → α) → ℝ := fun z => blockProdLaw (fun p => G.Q (z p))
  have hw0 : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg fun p _ => G.w_nonneg _
  have hw1 : ∑ z, w z = 1 := by
    show ∑ z : P → Fin G.n, ∏ p, G.w (z p) = 1
    rw [Nightfall.ProductSpace.RowBound.sum_prod_eq_prod_sum (fun _ : P => G.w)]
    exact Finset.prod_eq_one fun p _ => G.w_total
  have hQ0 : ∀ z x, 0 ≤ Q z x := fun z x => Finset.prod_nonneg fun p _ => G.Q_nonneg _ _
  have hQ1 : ∀ z, ∑ x, Q z x = 1 := fun z => blockProdLaw_total _ fun p => G.Q_total _
  have hA : ∀ z, ProductAllowedH (A := fun _ : P × C => α) (Q z) := by
    intro z
    refine ⟨fun j => PP (z j.1) j.2, fun j a => hPP0 (z j.1) j.2 a,
      fun j => hPP1 (z j.1) j.2, ?_⟩
    funext x
    show ∏ p, G.Q (z p) (fun c => x (p, c)) = ∏ j : P × C, PP (z j.1) j.2 (x j)
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hPPQ (z p)]
    rfl
  have hout : mixture w Q = blockProdLaw (fun _ : P => ρ) := by
    funext x
    show ∑ z : P → Fin G.n, (∏ p, G.w (z p)) * ∏ p, G.Q (z p) (fun c => x (p, c)) =
      ∏ p, ρ (fun c => x (p, c))
    simp only [← Finset.prod_mul_distrib]
    rw [Nightfall.ProductSpace.RowBound.sum_prod_eq_prod_sum
      (fun p s => G.w s * G.Q s (fun c => x (p, c)))]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact congrFun G.output (fun c => x (p, c))
  obtain ⟨G', hG'⟩ := finite_generator_of_mixture (ProductAllowedH (A := fun _ : P × C => α))
    _ w Q hw0 hw1 hQ0 hQ1 hA hout
  have h0 := blockProdLaw_nonneg (fun _ : P => ρ) (fun _ => hρ0)
  have h1 := blockProdLaw_total (fun _ : P => ρ) (fun _ => hρ1)
  refine (wynerH_le_cost _ h0 h1 G').trans (le_of_eq ?_)
  rw [hG']
  show generatorInfo w Q = Fintype.card P * generatorInfo G.w G.Q
  unfold generatorInfo
  rw [hout, entropy_blockProdLaw _ (fun _ => hρ1), G.output]
  have hent : ∀ z, entropy (Q z) = ∑ p, entropy (G.Q (z p)) := fun z =>
    entropy_blockProdLaw _ fun p => G.Q_total _
  simp only [hent]
  have hmarg : ∀ p, ∑ z : P → Fin G.n, w z * entropy (G.Q (z p)) =
      ∑ t, G.w t * entropy (G.Q t) := by
    intro p
    calc ∑ z : P → Fin G.n, w z * entropy (G.Q (z p))
        = ∑ z : P → Fin G.n, (∏ p' ∈ univ.erase p, G.w (z p')) *
            (G.w (z p) * entropy (G.Q (z p))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          show (∏ p', G.w (z p')) * _ = _
          rw [← Finset.mul_prod_erase univ _ (mem_univ p)]
          ring
      _ = (∑ t, G.w t * entropy (G.Q t)) * ∏ p' ∈ univ.erase p, ∑ t, G.w t :=
          sum_pi_erase_mul_blocks (fun _ : P => G.w) p (fun t => G.w t * entropy (G.Q t))
      _ = ∑ t, G.w t * entropy (G.Q t) := by
          rw [Finset.prod_eq_one (fun _ _ => G.w_total), mul_one]
  have hsum : ∑ z : P → Fin G.n, w z * ∑ p, entropy (G.Q (z p)) =
      ∑ _p : P, ∑ t, G.w t * entropy (G.Q t) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => hmarg p
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Additivity for i.i.d. blocks:** `C_W(ρ^{⊗P}) = |P| · C_W(ρ)`. -/
theorem wynerH_iid (ρ : (C → α) → ℝ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∑ y, ρ y = 1) :
    wynerH (A := fun _ : P × C => α) (blockProdLaw (fun _ : P => ρ)) =
      Fintype.card P * wynerH (A := fun _ : C => α) ρ := by
  apply le_antisymm (wynerH_iid_le ρ hρ0 hρ1)
  have h := wynerH_blockProdLaw_ge (fun _ : P => ρ) (fun _ => hρ0) (fun _ => hρ1)
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

theorem blockProdLaw_factor_pos (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    {x : P × C → α} (hx : 0 < blockProdLaw ρ x) (p : P) : 0 < ρ p (fun c => x (p, c)) := by
  rcases (hρ0 p (fun c => x (p, c))).lt_or_eq with h | h
  · exact h
  · unfold blockProdLaw at hx
    rw [Finset.prod_eq_zero (mem_univ p) h.symm] at hx
    exact absurd hx (lt_irrefl 0)

/-- Edge-freeness of every block passes to independent blocks. -/
theorem blockProdLaw_no_edge (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    (hedge : ∀ p (y : C → α) (c : C) (a : α), 0 < ρ p y →
      0 < ρ p (Function.update y c a) → a = y c) :
    ∀ (x : P × C → α) (j : P × C) (a : α), 0 < blockProdLaw ρ x →
      0 < blockProdLaw ρ (Function.update x j a) → a = x j := by
  intro x j a hx hu
  have h1 := blockProdLaw_factor_pos ρ hρ0 hx j.1
  have h2 := blockProdLaw_factor_pos ρ hρ0 hu j.1
  have hfun : (fun c => Function.update x j a (j.1, c)) =
      Function.update (fun c => x (j.1, c)) j.2 a := by
    funext c
    by_cases hc : c = j.2
    · subst hc
      simp
    · rw [Function.update_of_ne hc, Function.update_of_ne]
      intro h
      apply hc
      rw [← h]
  rw [hfun] at h2
  exact hedge j.1 _ j.2 a h1 h2

/-- Coordinates of block `p` of the block alphabet `Ω^p` for the partition by `Prod.fst`. -/
def pairEquiv [Nonempty α] (p : P) :
    BlockAlph (β := α) (Prod.fst : P × C → P) p ≃ (C → α) where
  toFun b c := b ⟨(p, c), rfl⟩
  invFun y k := y k.1.2
  left_inv b := by
    funext k
    obtain ⟨⟨p', c⟩, hk⟩ := k
    subst hk
    rfl
  right_inv _ := rfl

/-- Grouping each block into one coordinate turns independent blocks into a product law:
`C_W^B = 0`. -/
theorem wynerH_pairs_zero [Nonempty α] (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    (hρ1 : ∀ p, ∑ y, ρ p y = 1) :
    wynerH (blockLaw (β := α) (Prod.fst : P × C → P) (blockProdLaw ρ)) = 0 := by
  apply wynerH_product_zero
  refine ⟨fun p b => ρ p (pairEquiv p b), fun p b => hρ0 p _, fun p => ?_, ?_⟩
  · exact (Equiv.sum_comp (pairEquiv p) (ρ p)).trans (hρ1 p)
  · funext y
    rfl

/-- **Simulation after pairing.** For independent blocks the regrouped simulation of
Proposition 3.2 runs at any `s > 0`: at most `|C| · n` original reads, with an error bound that
does not depend on the number of blocks. -/
theorem pairs_simulation [Nonempty α] (ρ : P → (C → α) → ℝ) (hρ0 : ∀ p y, 0 ≤ ρ p y)
    (hρ1 : ∀ p, ∑ y, ρ p y = 1)
    (f : (P × C → α) → ℝ) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : Nightfall.ProductSpace.RowBound.HasProdDegreeLE f d) (τ : ℝ) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) :
    ∃ t : Nightfall.ProductSpace.Simulation.DTree (P × C) α,
      (∀ x, t.queries x ≤ Fintype.card C * n) ∧
      ∑ x, blockProdLaw ρ x * (if ε < |f x - t.eval x| then (1 : ℝ) else 0) ≤
        ((Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) / (2 * Nightfall.Route1Polylog.gam d τ) +
          s / (Nightfall.Route1Polylog.etaC d τ ^ 2 *
            Nightfall.Route1Polylog.w0C (Real.pi ^ 2 * (d : ℝ) ^ 2 / 2) d τ)) / n +
          τ / ε ^ 2 := by
  have hb : ∀ i, (univ.filter (fun k : P × C => k.1 = i)).card ≤ Fintype.card C := by
    intro i
    calc (univ.filter (fun k : P × C => k.1 = i)).card
        ≤ (univ.image (fun c : C => (i, c))).card := by
          apply Finset.card_le_card
          intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_image]
          exact ⟨k.2, Finset.mem_univ _, Prod.ext hk.2.symm rfl⟩
      _ ≤ (univ : Finset C).card := Finset.card_image_le
      _ = Fintype.card C := Finset.card_univ
  have hW : wynerH (blockLaw (β := α) (Prod.fst : P × C → P) (blockProdLaw ρ)) < s := by
    rw [wynerH_pairs_zero ρ hρ0 hρ1]
    exact hs
  exact regrouping (Prod.fst : P × C → P) (blockProdLaw ρ) (blockProdLaw_nonneg ρ hρ0)
    (blockProdLaw_total ρ hρ1) (Fintype.card C) hb f hf01 d hd hdeg τ hτ hτ1 ε hε n hn s hW

end Blocks

/-! ### The two families of Corollary 3.3 -/
section Families

/-- One fair bit copied to both coordinates of a pair. -/
def dupMap (b : Bool) : Bool → Bool := fun _ => b

theorem dupMap_injective : Injective dupMap := fun _ _ h => congrFun h false

/-- Duplicated fair bit: `X_{2i-1} = X_{2i}` uniform. -/
noncomputable def dupPair : (Bool → Bool) → ℝ := pushMass dupMap (fun _ => (1 / 2 : ℝ))

theorem dupPair_nonneg (y : Bool → Bool) : 0 ≤ dupPair y :=
  pushMass_nonneg _ (fun _ => by norm_num) y

theorem dupPair_total : ∑ y, dupPair y = 1 := by
  unfold dupPair
  rw [pushMass_total]
  norm_num [Fintype.sum_bool]

theorem dupPair_pos {y : Bool → Bool} (hy : 0 < dupPair y) : y false = y true := by
  by_contra h
  have h0 : dupPair y = 0 :=
    pushMass_apply_of_not_mem dupMap _
      (fun b hb => h ((congrFun hb false).symm.trans (congrFun hb true)))
  linarith

theorem dupPair_no_edge (y : Bool → Bool) (c a : Bool) (hy : 0 < dupPair y)
    (hu : 0 < dupPair (Function.update y c a)) : a = y c := by
  have e1 := dupPair_pos hy
  have e2 := dupPair_pos hu
  cases c
  · rw [Function.update_self, Function.update_of_ne (by decide : (true : Bool) ≠ false)] at e2
    rw [e2, e1]
  · rw [Function.update_of_ne (by decide : (false : Bool) ≠ true), Function.update_self] at e2
    rw [← e2]
    exact e1

theorem entropy_dupPair : entropy dupPair = Real.log 2 := by
  unfold dupPair
  rw [entropy_pushMass dupMap_injective]
  unfold entropy
  simp only [Fintype.sum_bool, Real.negMulLog, one_div, Real.log_inv]
  ring

/-- `X = b`, `Y = b ⊕ n`. -/
def dsbsMap (bn : Bool × Bool) : Bool → Bool := fun c => if c then (bn.1 != bn.2) else bn.1

theorem dsbsMap_injective : Injective dsbsMap := by
  intro u v h
  have h0 := congrFun h false
  have h1 := congrFun h true
  obtain ⟨b, n⟩ := u
  obtain ⟨b', n'⟩ := v
  simp only [dsbsMap] at h0 h1
  revert h0 h1
  cases b <;> cases n <;> cases b' <;> cases n' <;> decide

/-- Doubly symmetric binary source: `X` uniform and `Y = X ⊕ Bern(q)`. -/
noncomputable def dsbs (q : ℝ) : (Bool → Bool) → ℝ :=
  pushMass dsbsMap (fun bn => (1 / 2 : ℝ) * (if bn.2 then q else 1 - q))

theorem dsbs_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (y : Bool → Bool) : 0 ≤ dsbs q y :=
  pushMass_nonneg _ (fun bn => by split_ifs <;> linarith) y

theorem dsbs_total (q : ℝ) : ∑ y, dsbs q y = 1 := by
  unfold dsbs
  rw [pushMass_total]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem dsbs_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (y : Bool → Bool) : 0 < dsbs q y := by
  have hy : dsbsMap (y false, y false != y true) = y := by
    funext c
    cases c <;> cases h1 : y false <;> cases h2 : y true <;> simp [dsbsMap, h1, h2]
  rw [← hy]
  unfold dsbs
  rw [pushMass_apply_of_inj dsbsMap_injective]
  show 0 < (1 / 2 : ℝ) * (if (y false != y true) = true then q else 1 - q)
  split_ifs <;> linarith

/-- Duplicated independent fair bits on `m` pairs. -/
noncomputable def dupFamily (m : ℕ) : (Fin m × Bool → Bool) → ℝ :=
  blockProdLaw (fun _ : Fin m => dupPair)

/-- Independent doubly symmetric pairs. -/
noncomputable def dsbsFamily (m : ℕ) (q : ℝ) : (Fin m × Bool → Bool) → ℝ :=
  blockProdLaw (fun _ : Fin m => dsbs q)

/-- The odd–even cut: the first coordinate `X_{2i-1}` of every pair. -/
def oddCut (m : ℕ) : Finset (Fin m × Bool) := univ.filter (fun j => j.2 = false)

theorem dupFamily_nonneg (m : ℕ) (x : Fin m × Bool → Bool) : 0 ≤ dupFamily m x :=
  blockProdLaw_nonneg _ (fun _ => dupPair_nonneg) x

theorem dupFamily_total (m : ℕ) : ∑ x, dupFamily m x = 1 :=
  blockProdLaw_total _ (fun _ => dupPair_total)

theorem entropy_dupFamily (m : ℕ) : entropy (dupFamily m) = m * Real.log 2 := by
  unfold dupFamily
  rw [entropy_blockProdLaw _ (fun _ => dupPair_total)]
  simp [entropy_dupPair]

/-- **Duplicated bits: `C_W = n/2` bits.** -/
theorem dupFamily_wyner (m : ℕ) :
    wynerH (A := fun _ : Fin m × Bool => Bool) (dupFamily m) = m * Real.log 2 := by
  rw [wynerH_eq_entropy_of_no_edge (A := fun _ : Fin m × Bool => Bool) _ (dupFamily_nonneg m)
    (dupFamily_total m)
    (blockProdLaw_no_edge _ (fun _ => dupPair_nonneg) (fun _ => dupPair_no_edge)),
    entropy_dupFamily]

theorem dupFamily_pos_pair {m : ℕ} {x : Fin m × Bool → Bool} (hx : 0 < dupFamily m x)
    (i : Fin m) : x (i, false) = x (i, true) :=
  dupPair_pos (blockProdLaw_factor_pos _ (fun _ => dupPair_nonneg) hx i)

theorem mem_oddCut (m : ℕ) (i : Fin m) : (i, false) ∈ oddCut m :=
  Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩

theorem mem_evenCut (m : ℕ) (i : Fin m) : (i, true) ∈ univ \ oddCut m :=
  Finset.mem_sdiff.mpr ⟨mem_univ _, fun h => by simp [oddCut] at h⟩

/-- Every cut path inside the duplicated-bit support is trivial. -/
theorem dupFamily_cutPath_eq {m : ℕ} {u v : PosSupport (dupFamily m)}
    (h : CutPath (dupFamily m) (oddCut m) u v) : u = v := by
  induction h with
  | refl _ => rfl
  | left x y hxy =>
    apply Subtype.ext
    funext j
    obtain ⟨i, c⟩ := j
    have hx := dupFamily_pos_pair x.property i
    have hy := dupFamily_pos_pair y.property i
    have he := hxy (i, false) (mem_oddCut m i)
    cases c
    · exact he
    · rw [← hx, ← hy]
      exact he
  | right x y hxy =>
    apply Subtype.ext
    funext j
    obtain ⟨i, c⟩ := j
    have hx := dupFamily_pos_pair x.property i
    have hy := dupFamily_pos_pair y.property i
    have he := hxy (i, true) (mem_evenCut m i)
    cases c
    · rw [hx, hy]
      exact he
    · exact he
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Duplicated bits: `C_GK` is one bit per pair across the odd–even cut.** -/
theorem dupFamily_gk (m : ℕ) (x₀ : PosSupport (dupFamily m)) :
    entropy (sliceMass (sideLabel (dupFamily m) (oddCut m) (oddCut m) x₀) (dupFamily m)) =
      m * Real.log 2 := by
  rw [entropy_sliceMass_of_inj _ _ (dupFamily_nonneg m), entropy_dupFamily]
  intro x y hx hy hxy
  rw [sideLabel_on_support _ _ _ (Or.inl rfl) x₀ ⟨x, hx⟩,
    sideLabel_on_support _ _ _ (Or.inl rfl) x₀ ⟨y, hy⟩] at hxy
  have hp := dupFamily_cutPath_eq (Quotient.exact hxy)
  exact congrArg Subtype.val hp

theorem dsbsFamily_pos {m : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x : Fin m × Bool → Bool) : 0 < dsbsFamily m q x := by
  unfold dsbsFamily blockProdLaw
  exact Finset.prod_pos fun i _ => dsbs_pos hq0 hq1 _

/-- **Independent doubly symmetric pairs: `C_W = (n/2) · C_W(DSBS)`.** -/
theorem dsbsFamily_wyner (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    wynerH (A := fun _ : Fin m × Bool => Bool) (dsbsFamily m q) =
      m * wynerH (A := fun _ : Bool => Bool) (dsbs q) := by
  unfold dsbsFamily
  rw [wynerH_iid (P := Fin m) (dsbs q) (dsbs_nonneg hq0 hq1) (dsbs_total q), Fintype.card_fin]

/-- **Independent doubly symmetric pairs: `C_GK = 0` (full support).** -/
theorem dsbsFamily_gk (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (x₀ : PosSupport (dsbsFamily m q)) :
    entropy (sliceMass (sideLabel (dsbsFamily m q) (oddCut m) (oddCut m) x₀)
      (dsbsFamily m q)) = 0 := by
  apply entropy_sliceMass_of_const _ _
    (fun x => (dsbsFamily_pos hq0 hq1 x).le)
    (blockProdLaw_total _ (fun _ => dsbs_total q))
    (sideLabel (dsbsFamily m q) (oddCut m) (oddCut m) x₀ x₀.val)
  intro x hx
  rw [sideLabel_on_support _ _ _ (Or.inl rfl) x₀ ⟨x, hx⟩,
    sideLabel_on_support _ _ _ (Or.inl rfl) x₀ x₀]
  apply Quotient.sound
  let z : Fin m × Bool → Bool := fun j => if j ∈ oddCut m then x j else x₀.val j
  have hz : 0 < dsbsFamily m q z := dsbsFamily_pos hq0 hq1 z
  refine CutPath.trans (CutPath.left _ ⟨z, hz⟩ ?_) (CutPath.right _ _ ?_)
  · intro j hj
    show x j = if j ∈ oddCut m then x j else x₀.val j
    rw [if_pos hj]
  · intro j hj
    show (if j ∈ oddCut m then x j else x₀.val j) = x₀.val j
    rw [if_neg (Finset.mem_sdiff.mp hj).2]

/-- **Pairing gives `C_W^B = 0` for both families.** -/
theorem dupFamily_pairs_zero (m : ℕ) :
    wynerH (blockLaw (β := Bool) (Prod.fst : Fin m × Bool → Fin m) (dupFamily m)) = 0 :=
  wynerH_pairs_zero _ (fun _ => dupPair_nonneg) (fun _ => dupPair_total)

theorem dsbsFamily_pairs_zero (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    wynerH (blockLaw (β := Bool) (Prod.fst : Fin m × Bool → Fin m) (dsbsFamily m q)) = 0 :=
  wynerH_pairs_zero _ (fun _ => dsbs_nonneg hq0 hq1) (fun _ => dsbs_total q)

end Families

end Nightfall.GEv6.BlockLocal
