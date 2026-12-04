import GEMixStage1

/-! Theorem 5.6 (`thm:mix`, affine mixtures with a common linear part). Pieces `w ∈ W` have
weights `p_w` and translation signs `σ^w = ±1`; under `w` the coordinates are
`x_a = σ^w_a χ_{ℓ(a)}(s)` with `s` uniform. Stage 1 reads the set `S` of `stage1`. Classes are
labels modulo `Λ = span ℓ(S)`, with a fixed representative per class and a fixed decoding
set `S'(a) ⊆ S` (Lemma 5.3). Stage 2 runs the greedy sign rule of Lemma 5.5 for `k` requests
on the exact posterior of the decoded sign vector `Z = ε(W)` given the stage-1 transcript,
each request reading `a` and its representative; the output is `T = G_κ(Ẑ(Y_k))`, the
class-diagonal acceptance at the leaf's coordinatewise posterior majority. We prove
`E(g - T)² ≤ 2η` when `k = ⌈2B/η⌉` (`k = 0` when `B = H₂(ε(W)) = 0`), the read-tree facts
(the output depends only on the transcript and the requested signs; each requested sign is
decoded exactly from the reads; at most `|S| + 2k` coordinates are read), and
`2k ≤ 4B/η + 2`. -/

namespace Nightfall.GEv6.Mix
open Finset Nightfall.GEv6 Nightfall.GEv6.OneQuery Nightfall.StructuralInformation.T2UniformParseval

theorem sum4_swap' {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ i, ∑ j, ∑ c, ∑ d, F i j c d) = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d := by
  calc (∑ i, ∑ j, ∑ c, ∑ d, F i j c d) = ∑ i, ∑ c, ∑ j, ∑ d, F i j c d :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ c, ∑ d, ∑ j, F i j c d :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ i, ∑ d, ∑ j, F i j c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i, ∑ j, F i j c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-- `±1` encoding of booleans. -/
def zr (b : Bool) : ℝ := if b then 1 else -1

theorem zr_mul_self (b : Bool) : zr b * zr b = 1 := by cases b <;> simp [zr]

theorem zr_decide {c : ℝ} (hc : c = 1 ∨ c = -1) : zr (decide (c = 1)) = c := by
  rcases hc with rfl | rfl <;> norm_num [zr]

section Tree
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Coordinate access on decoded sign vectors. -/
def ev (a : ι) (z : ι → Bool) : Bool := z a

/-- Coordinatewise posterior majority (ties to `true`). -/
noncomputable def maj (ν : (ι → Bool) → ℝ) : ι → Bool :=
  fun a => decide (massIf ev ν a false ≤ massIf ev ν a true)

/-- The leaf majority reached by following the answers `z` along the greedy path. -/
noncomputable def pathMaj : ℕ → ((ι → Bool) → ℝ) → (ι → Bool) → (ι → Bool)
  | 0, ν, _ => maj ν
  | k + 1, ν, z => pathMaj k (restrictB ev ν (greedyCoord ev ν) (z (greedyCoord ev ν))) z

/-- The coordinates whose signs are requested along the path of `z`. -/
noncomputable def pathCoords : ℕ → ((ι → Bool) → ℝ) → (ι → Bool) → Finset ι
  | 0, _, _ => ∅
  | k + 1, ν, z => insert (greedyCoord ev ν)
      (pathCoords k (restrictB ev ν (greedyCoord ev ν) (z (greedyCoord ev ν))) z)

theorem pathCoords_card (k : ℕ) : ∀ (ν : (ι → Bool) → ℝ) (z : ι → Bool),
    (pathCoords k ν z).card ≤ k := by
  induction k with
  | zero => intro ν z; simp [pathCoords]
  | succ k ih =>
    intro ν z
    show (insert _ _ : Finset ι).card ≤ k + 1
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _ _))

/-- **Adaptivity is through requested signs only.** Two sign vectors that agree on the
requested coordinates of the path of `z` follow the same path and reach the same leaf. -/
theorem pathMaj_congr (k : ℕ) : ∀ (ν : (ι → Bool) → ℝ) (z z' : ι → Bool),
    (∀ a ∈ pathCoords k ν z, z a = z' a) →
      pathMaj k ν z = pathMaj k ν z' ∧ pathCoords k ν z = pathCoords k ν z' := by
  induction k with
  | zero => intro ν z z' _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro ν z z' h
    have ha : z (greedyCoord ev ν) = z' (greedyCoord ev ν) :=
      h _ (Finset.mem_insert_self _ _)
    have hrest : ∀ a ∈ pathCoords k (restrictB ev ν (greedyCoord ev ν)
        (z (greedyCoord ev ν))) z, z a = z' a :=
      fun a ha' => h a (Finset.mem_insert_of_mem ha')
    obtain ⟨h1, h2⟩ := ih _ z z' hrest
    refine ⟨?_, ?_⟩
    · show pathMaj k (restrictB ev ν (greedyCoord ev ν) (z (greedyCoord ev ν))) z =
        pathMaj k (restrictB ev ν (greedyCoord ev ν) (z' (greedyCoord ev ν))) z'
      rw [← ha]
      exact h1
    · show insert (greedyCoord ev ν) (pathCoords k (restrictB ev ν (greedyCoord ev ν)
          (z (greedyCoord ev ν))) z) =
        insert (greedyCoord ev ν) (pathCoords k (restrictB ev ν (greedyCoord ev ν)
          (z' (greedyCoord ev ν))) z')
      rw [← ha, h2]

/-- `π`-weighted disagreement mass. -/
noncomputable def dis (pw : ι → ℝ) (z zh : ι → Bool) : ℝ :=
  ∑ a, pw a * (if z a = zh a then 0 else 1)

theorem maj_error (pw : ι → ℝ) (ν : (ι → Bool) → ℝ) :
    ∑ z, ν z * dis pw z (maj ν) = lossMass ev pw ν := by
  unfold dis lossMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  have hmass : ∀ b : Bool, massIf ev ν a b = ∑ z, (if z a = b then ν z else 0) := by
    intro b; rfl
  unfold minority
  by_cases h : massIf ev ν a false ≤ massIf ev ν a true
  · have hm : maj ν a = true := by
      show decide (massIf ev ν a false ≤ massIf ev ν a true) = true
      exact decide_eq_true h
    rw [hm, min_eq_right h, hmass false, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    cases hz : z a <;> simp <;> ring
  · have hm : maj ν a = false := by
      show decide (massIf ev ν a false ≤ massIf ev ν a true) = false
      exact decide_eq_false h
    rw [not_le] at h
    rw [hm, min_eq_left h.le, hmass true, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    cases hz : z a <;> simp <;> ring

/-- **Leaf error equals the layer sum.** Following the greedy path to depth `k` and taking
the leaf majority, the expected `π`-weighted disagreement is `r_k`. -/
theorem leaf_error (pw : ι → ℝ) (k : ℕ) : ∀ ν : (ι → Bool) → ℝ,
    ∑ z, ν z * dis pw z (pathMaj k ν z) = layer ev pw k ν := by
  induction k with
  | zero => intro ν; exact maj_error pw ν
  | succ k ih =>
    intro ν
    set a := greedyCoord ev ν with ha
    have hsplit : ∀ z, ν z * dis pw z (pathMaj (k + 1) ν z) =
        restrictB ev ν a true z * dis pw z (pathMaj k (restrictB ev ν a true) z) +
          restrictB ev ν a false z * dis pw z (pathMaj k (restrictB ev ν a false) z) := by
      intro z
      show ν z * dis pw z (pathMaj k (restrictB ev ν a (z a)) z) = _
      unfold restrictB ev
      cases hz : z a <;> simp [hz]
    rw [Finset.sum_congr rfl (fun z _ => hsplit z), Finset.sum_add_distrib, ih, ih]
    rfl

end Tree

section Assembly
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {W : Type} [Fintype W]

attribute [local instance] quotFintype

open Classical

/-- `Λ = span ℓ(S)`. -/
abbrev Lam (ℓ : ι → V) (S : Finset ι) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) (ℓ '' (S : Set ι))

/-- Class of `ℓ(a)` modulo `Λ`. -/
noncomputable def clsOf (ℓ : ι → V) (S : Finset ι) (a : ι) : V ⧸ Lam ℓ S :=
  Submodule.Quotient.mk (ℓ a)

/-- The fixed representative of the class of `a`. -/
noncomputable def repOf (ℓ : ι → V) (S : Finset ι) (a : ι) : ι :=
  Classical.epsilon (fun b => clsOf ℓ S b = clsOf ℓ S a)

theorem repOf_cls (ℓ : ι → V) (S : Finset ι) (a : ι) :
    clsOf ℓ S (repOf ℓ S a) = clsOf ℓ S a :=
  Classical.epsilon_spec (p := fun b => clsOf ℓ S b = clsOf ℓ S a) ⟨a, rfl⟩

theorem repOf_const (ℓ : ι → V) (S : Finset ι) (a b : ι) (h : clsOf ℓ S a = clsOf ℓ S b) :
    repOf ℓ S a = repOf ℓ S b := by
  unfold repOf
  rw [h]

theorem class_mem (ℓ : ι → V) (S : Finset ι) (a : ι) :
    ℓ a + ℓ (repOf ℓ S a) ∈ Lam ℓ S := by
  have h := repOf_cls ℓ S a
  unfold clsOf at h
  rw [Submodule.Quotient.eq] at h
  have e : ℓ a + ℓ (repOf ℓ S a) = (ℓ (repOf ℓ S a) - ℓ a) + (ℓ a + ℓ a) := by abel
  rw [e, binary_add_self_zero, add_zero]
  exact h

/-- The decoding set `S'(a) ⊆ S` of Lemma 5.3. -/
noncomputable def decSet (ℓ : ι → V) (S : Finset ι) (a : ι) : Finset ι :=
  Classical.choose (lem_sign ℓ S a (repOf ℓ S a) (class_mem ℓ S a))

theorem decSet_spec (ℓ : ι → V) (S : Finset ι) (a : ι) :
    decSet ℓ S a ⊆ S ∧ ∑ j ∈ decSet ℓ S a, ℓ j = ℓ a + ℓ (repOf ℓ S a) := by
  have h := Classical.choose_spec (lem_sign ℓ S a (repOf ℓ S a) (class_mem ℓ S a))
  exact ⟨h.1, h.2.1⟩

/-- Decoded sign `ε_a(w)`. -/
noncomputable def eps (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (a : ι) : ℝ :=
  σ a * σ (repOf ℓ S a) * ∏ j ∈ decSet ℓ S a, σ j

theorem pm_one_mul {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem pm_one_of_sq {x : ℝ} (h : x * x = 1) : x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

theorem prod_pm_one (T : Finset ι) (c : ι → ℝ) (hc : ∀ j, c j = 1 ∨ c j = -1) :
    ∏ j ∈ T, c j = 1 ∨ ∏ j ∈ T, c j = -1 := by
  induction T using Finset.induction_on with
  | empty => left; simp
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj]
    exact pm_one_mul (hc j) ih

theorem eps_pm (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1) (a : ι) :
    eps ℓ S σ a = 1 ∨ eps ℓ S σ a = -1 :=
  pm_one_mul (pm_one_mul (pm_one_of_sq (hσ a)) (pm_one_of_sq (hσ _)))
    (prod_pm_one _ σ (fun j => pm_one_of_sq (hσ j)))

/-- The decoded sign vector `Z = ε(W)` as booleans. -/
noncomputable def Zdec (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) : ι → Bool :=
  fun a => decide (eps ℓ S σ a = 1)

theorem coord_pm (ℓ : ι → V) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1) (s : AddChar V ℂ) (j : ι) :
    coord ℓ σ s j = 1 ∨ coord ℓ σ s j = -1 :=
  pm_one_of_sq (by rw [decoded_self, hσ])

/-- **Decoding from reads.** For every secret, the requested sign is
`x_a x_{r(a)} ∏_{S'(a)} x_j`, read from `a`, its representative and the stage-1 set. -/
theorem decode_from_reads (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (s : AddChar V ℂ) (a : ι) :
    zr (Zdec ℓ S σ a) =
      coord ℓ σ s a * coord ℓ σ s (repOf ℓ S a) * ∏ j ∈ decSet ℓ S a, coord ℓ σ s j := by
  unfold Zdec
  rw [zr_decide (eps_pm ℓ S σ hσ a), sign_decoding ℓ σ s a (repOf ℓ S a) (decSet ℓ S a)
    (decSet_spec ℓ S a).2]
  rfl

/-- Stage-1 transcript, masked to `S`. -/
noncomputable def Xread (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (s : AddChar V ℂ) : ι → Bool :=
  fun j => if j ∈ S then decide (coord ℓ σ s j = 1) else false

/-- `κ_a = ∏_{S'(a)} x_j`, from the transcript. -/
noncomputable def kap (ℓ : ι → V) (S : Finset ι) (x : ι → Bool) (a : ι) : ℝ :=
  ∏ j ∈ decSet ℓ S a, zr (x j)

theorem kap_Xread (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (hσ : ∀ a, σ a * σ a = 1)
    (s : AddChar V ℂ) (a : ι) :
    kap ℓ S (Xread ℓ S σ s) a = ∏ j ∈ decSet ℓ S a, coord ℓ σ s j := by
  unfold kap
  apply Finset.prod_congr rfl
  intro j hj
  unfold Xread
  rw [if_pos ((decSet_spec ℓ S a).1 hj)]
  exact zr_decide (coord_pm ℓ σ hσ s j)

theorem kap_pm (ℓ : ι → V) (S : Finset ι) (x : ι → Bool) (a : ι) :
    kap ℓ S x a = 1 ∨ kap ℓ S x a = -1 :=
  prod_pm_one _ (fun j => zr (x j)) (fun j => by cases x j <;> simp [zr])

theorem Xread_post (ℓ : ι → V) (S : Finset ι) (σ : ι → ℝ) (s0 : AddChar V ℂ)
    (t : AddChar (V ⧸ Lam ℓ S) ℂ) : Xread ℓ S σ (post (Lam ℓ S) s0 t) = Xread ℓ S σ s0 := by
  funext j
  unfold Xread
  split_ifs with hj
  · have hmem : ℓ j ∈ Lam ℓ S := Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hc : coord ℓ σ (post (Lam ℓ S) s0 t) j = coord ℓ σ s0 j := by
      unfold coord
      rw [sign_post, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
      have h1 : sign t (0 : V ⧸ Lam ℓ S) = 1 := by simp [sign]
      rw [h1, mul_one]
    rw [hc]
  · rfl

/-- Joint mass of (stage-1 transcript, decoded sign vector). -/
noncomputable def nuX (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (σ : W → ι → ℝ)
    (x z : ι → Bool) : ℝ :=
  ∑ w, ∑ s : AddChar V ℂ, p w / (Fintype.card (AddChar V ℂ) : ℝ) *
    (if Xread ℓ S (σ w) s = x then (if Zdec ℓ S (σ w) = z then 1 else 0) else 0)

/-- The stage-2 output `T = G_κ(Ẑ(Y_k))`. -/
noncomputable def estimator (ℓ : ι → V) (S : Finset ι) (pw : ι → ℝ) (Kh : ι → ι → ℂ)
    (p : W → ℝ) (σ : W → ι → ℝ) (k : ℕ) (w : W) (s : AddChar V ℂ) : ℝ :=
  blockG (clsOf ℓ S) (gram pw Kh)
    (fun a => zr (pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)) a) *
      kap ℓ S (Xread ℓ S (σ w) s) a)

/-- Mean-square error over pieces and a uniform secret. -/
noncomputable def mse (ℓ : ι → V) (pw : ι → ℝ) (Kh : ι → ι → ℂ) (p : W → ℝ)
    (σ : W → ι → ℝ) (T : W → AddChar V ℂ → ℝ) : ℝ :=
  ∑ w, p w * ((∑ s : AddChar V ℂ, (gPiece ℓ pw Kh (σ w) s - T w s) ^ 2) /
    (Fintype.card (AddChar V ℂ) : ℝ))

/-- The `Z`-marginal of the joint mass is the law of the decoded sign vector `ε(W)`. -/
theorem nuX_marginal (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (σ : W → ι → ℝ) (z : ι → Bool) :
    ∑ x, nuX ℓ S p σ x z = ∑ w, p w * (if Zdec ℓ S (σ w) = z then 1 else 0) := by
  unfold nuX
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_comm]
  have h : ∀ s : AddChar V ℂ, ∑ x : ι → Bool, p w / (Fintype.card (AddChar V ℂ) : ℝ) *
      (if Xread ℓ S (σ w) s = x then (if Zdec ℓ S (σ w) = z then 1 else 0) else 0) =
      p w / (Fintype.card (AddChar V ℂ) : ℝ) * (if Zdec ℓ S (σ w) = z then 1 else 0) := by
    intro s
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card (AddChar V ℂ) : ℝ) ≠ 0 := card_addChar_pos.ne'
  field_simp

/-- **`B = H₂(ε(W))`.** The stage-2 budget of `thm_mix` is the entropy (nats, before dividing
by `ln 2`) of the law of the decoded sign vector. -/
theorem budget_eq_entropy (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (hp1 : ∑ w, p w = 1)
    (σ : W → ι → ℝ) :
    Hm (fun z => ∑ x, nuX ℓ S p σ x z) =
      entropy (fun z : ι → Bool => ∑ w, p w * (if Zdec ℓ S (σ w) = z then 1 else 0)) := by
  have ht : ∑ z : ι → Bool, ∑ w, p w * (if Zdec ℓ S (σ w) = z then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_comm]
    simp [hp1]
  unfold Hm entropy
  simp only [nuX_marginal]
  rw [ht, Real.negMulLog_one, sub_zero]

/-- Regrouping a function of `(x_S, Z)` by the joint mass. -/
theorem regroup (ℓ : ι → V) (S : Finset ι) (p : W → ℝ) (σ : W → ι → ℝ)
    (F : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ w, p w * ((∑ s : AddChar V ℂ, F (Xread ℓ S (σ w) s) (Zdec ℓ S (σ w))) /
      (Fintype.card (AddChar V ℂ) : ℝ)) =
      ∑ x, ∑ z, nuX ℓ S p σ x z * F x z := by
  unfold nuX
  simp only [Finset.sum_mul]
  rw [sum4_swap']
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  have hc : ∀ x z : ι → Bool, p w / (Fintype.card (AddChar V ℂ) : ℝ) *
      (if Xread ℓ S (σ w) s = x then (if Zdec ℓ S (σ w) = z then 1 else 0) else 0) * F x z =
      if Xread ℓ S (σ w) s = x then (if Zdec ℓ S (σ w) = z then
        p w / (Fintype.card (AddChar V ℂ) : ℝ) * F x z else 0) else 0 := by
    intro x z
    split_ifs <;> ring
  simp only [hc]
  rw [Finset.sum_eq_single (Xread ℓ S (σ w) s)]
  · simp only [if_true, eq_self_iff_true]
    rw [Finset.sum_eq_single (Zdec ℓ S (σ w))]
    · simp only [if_true, eq_self_iff_true]
      ring
    · intro z _ hz
      simp [Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthogonality of the posterior mean: if `h` is constant on posterior classes, then
`∑ (f - h)² = ∑ (f - E[f | reads])² + ∑ (E[f | reads] - h)²`. -/
theorem orth_decomp (L : Submodule (ZMod 2) V) (f h : AddChar V ℂ → ℝ)
    (hh : ∀ s0 t, h (post L s0 t) = h s0) :
    ∑ s, (f s - h s) ^ 2 =
      ∑ s, (f s - postMean L f s) ^ 2 + ∑ s, (postMean L f s - h s) ^ 2 := by
  have hN : (Fintype.card (V ⧸ L) : ℝ) ≠ 0 := by positivity
  set c : AddChar V ℂ → ℝ := fun s => (f s - postMean L f s) * (postMean L f s - h s) with hcdef
  have hshift : ∀ t : AddChar (V ⧸ L) ℂ, ∑ s, c s = ∑ s0, c (post L s0 t) := by
    intro t
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (post_invol L t))]
    rfl
  have hsum : (Fintype.card (V ⧸ L) : ℝ) * ∑ s, c s = 0 := by
    rw [← card_addChar_quot L, Finset.sum_mul]
    simp only [one_mul]
    rw [Finset.sum_congr rfl (fun t _ => hshift t), Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s0 _
    have hc : ∀ t, c (post L s0 t) =
        (f (post L s0 t) - postMean L f s0) * (postMean L f s0 - h s0) := by
      intro t
      simp only [hcdef, postMean_post, hh]
    rw [Finset.sum_congr rfl (fun t _ => hc t), ← Finset.sum_mul]
    have hm : ∑ t : AddChar (V ⧸ L) ℂ, (f (post L s0 t) - postMean L f s0) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ _t : AddChar (V ⧸ L) ℂ, postMean L f s0 =
          (Fintype.card (V ⧸ L) : ℝ) * postMean L f s0 := by
        rw [← card_addChar_quot L, Finset.sum_mul, Finset.sum_congr rfl (fun _ _ => one_mul _)]
      rw [h1]
      unfold postMean
      field_simp
      ring
    rw [hm, zero_mul]
  have hc0 : ∑ s, c s = 0 := by
    rcases mul_eq_zero.mp hsum with h1 | h1
    · exact absurd h1 hN
    · exact h1
  have e : ∀ s, (f s - h s) ^ 2 =
      (f s - postMean L f s) ^ 2 + (postMean L f s - h s) ^ 2 + 2 * c s := by
    intro s; simp only [hcdef]; ring
  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hc0, mul_zero, add_zero]

/-- Choice of the number of stage-2 requests. -/
noncomputable def kOf (B η : ℝ) : ℕ := if B = 0 then 0 else ⌈2 * B / η⌉₊

theorem kOf_spec (B η : ℝ) (hB : 0 ≤ B) (hη : 0 < η) :
    ((B = 0 ∧ kOf B η = 0) ∨ (1 ≤ kOf B η ∧ 2 * B ≤ kOf B η * η)) ∧
      2 * (kOf B η : ℝ) ≤ 4 * B / η + 2 := by
  unfold kOf
  by_cases h : B = 0
  · rw [if_pos h]
    refine ⟨Or.inl ⟨h, rfl⟩, ?_⟩
    rw [h]
    norm_num
  · rw [if_neg h]
    have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm h)
    have hx : 0 < 2 * B / η := by positivity
    refine ⟨Or.inr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne', ?_⟩, ?_⟩
    · have := Nat.le_ceil (2 * B / η)
      rw [div_le_iff₀ hη] at this
      linarith
    · have := Nat.ceil_lt_add_one hx.le
      have e : 4 * B / η = 2 * (2 * B / η) := by ring
      rw [e]
      linarith

/-- **Theorem 5.6 (affine mixtures with a common linear part).** For every source of this
form and every `η ∈ (0,1]` there is a stage-1 set `S`, depending only on `ℓ` and `π`, with
`|S| ≤ min(dim span ℓ(ι), H₂(ℓ_*π)/(2η))`, such that for every effect `0 ⪯ K̂ ⪯ I`, with
`B = H₂(ε(W))` and `k = ⌈2B/η⌉` (`k = 0` if `B = 0`), the deterministic adaptive estimator
`T = G_κ(Ẑ(Y_k))` has mean-square error at most `2η`; it depends only on the stage-1
transcript and the `k` requested signs, each requested sign is decoded exactly from `a`, its
representative and `S`, at most `|S| + 2k` coordinates are read, and `2k ≤ 4B/η + 2`. -/
theorem thm_mix (ℓ : ι → V) (pw : ι → ℝ) (hpw : ∀ a, 0 ≤ pw a) (hpw1 : ∑ a, pw a = 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ S : Finset ι, (∀ j ∈ S, 0 < pw j) ∧
      S.card ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ℓ)) ∧
      (S.card : ℝ) ≤ entropy (pushV ℓ pw) / (2 * η * Real.log 2) ∧
      ∀ (Kh : ι → ι → ℂ), IsEffect Kh →
      ∀ (p : W → ℝ), (∀ w, 0 ≤ p w) → ∑ w, p w = 1 →
      ∀ (σ : W → ι → ℝ), (∀ w a, σ w a * σ w a = 1) →
        let B := Hm (fun z => ∑ x, nuX ℓ S p σ x z) / Real.log 2
        let k := kOf B η
        mse ℓ pw Kh p σ (estimator ℓ S pw Kh p σ k) ≤ 2 * η ∧
        2 * (k : ℝ) ≤ 4 * B / η + 2 ∧
        (∀ w s s' z', Xread ℓ S (σ w) s = Xread ℓ S (σ w) s' →
          (∀ a ∈ pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)),
            Zdec ℓ S (σ w) a = z' a) →
          pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)) =
            pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s')) z') ∧
        (∀ w s a, zr (Zdec ℓ S (σ w) a) = coord ℓ (σ w) s a * coord ℓ (σ w) s (repOf ℓ S a) *
            ∏ j ∈ decSet ℓ S a, coord ℓ (σ w) s j) ∧
        (∀ a, decSet ℓ S a ⊆ S) ∧
        (∀ w s, (S ∪ (pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w))).biUnion
            (fun a => {a, repOf ℓ S a})).card ≤ S.card + 2 * k) := by
  obtain ⟨S, h1, h2, h3, h4⟩ := stage1 ℓ pw hpw hpw1 η hη
  refine ⟨S, h1, h2, h3, ?_⟩
  intro Kh hK p hp hp1 σ hσ B k
  have hNV : (0 : ℝ) < Fintype.card (AddChar V ℂ) := card_addChar_pos
  have hnu : ∀ x z, 0 ≤ nuX ℓ S p σ x z := by
    intro x z
    unfold nuX
    apply Finset.sum_nonneg; intro w _
    apply Finset.sum_nonneg; intro s _
    apply mul_nonneg (div_nonneg (hp w) hNV.le)
    split_ifs <;> norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := div_nonneg (Hm_nonneg (fun z => Finset.sum_nonneg (fun x _ => hnu x z)))
    hl.le
  obtain ⟨hk, hk2⟩ := kOf_spec B η hB hη
  have hQ := gram_isPiEffect pw hpw Kh hK
  -- per piece: exact orthogonal split
  have hsplit : ∀ w, ∑ s, (gPiece ℓ pw Kh (σ w) s - estimator ℓ S pw Kh p σ k w s) ^ 2 =
      ∑ s, (gPiece ℓ pw Kh (σ w) s - postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s) ^ 2 +
      ∑ s, (postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s -
        estimator ℓ S pw Kh p σ k w s) ^ 2 := by
    intro w
    apply orth_decomp
    intro s0 t
    unfold estimator
    rw [Xread_post]
  -- stage 1 term
  have hstage1 : ∀ w, (∑ s, (gPiece ℓ pw Kh (σ w) s -
      postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s) ^ 2) /
        (Fintype.card (AddChar V ℂ) : ℝ) ≤ η :=
    fun w => bayes_mse_le _ _ η (h4 Kh hK (σ w) (hσ w))
  -- stage 2 term: pointwise Lipschitz bound
  have hG : ∀ w s, postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s =
      blockG (clsOf ℓ S) (gram pw Kh)
        (fun a => zr (Zdec ℓ S (σ w) a) * kap ℓ S (Xread ℓ S (σ w) s) a) := by
    intro w s
    have h := cond_mean_decoded (Lam ℓ S) ℓ (σ w) (hσ w) (gram pw Kh) s (repOf ℓ S)
      (fun a b hab => repOf_const ℓ S a b hab) (decSet ℓ S) (fun a => (decSet_spec ℓ S a).2)
    unfold gPiece
    rw [show (fun s => accept (gram pw Kh) (coord ℓ (σ w) s)) = pieceAccept ℓ (σ w) (gram pw Kh)
      from rfl, h]
    unfold blockG clsOf
    beta_reduce
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [kap_Xread ℓ S (σ w) (hσ w) s a, kap_Xread ℓ S (σ w) (hσ w) s b]
    unfold Zdec
    rw [zr_decide (eps_pm ℓ S (σ w) (hσ w) a), zr_decide (eps_pm ℓ S (σ w) (hσ w) b)]
    rfl
  have hlip : ∀ w s, (postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s -
      estimator ℓ S pw Kh p σ k w s) ^ 2 ≤
      4 * dis pw (Zdec ℓ S (σ w))
        (pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w))) := by
    intro w s
    rw [hG w s]
    unfold estimator
    set x := Xread ℓ S (σ w) s
    set zh := pathMaj k (nuX ℓ S p σ x) (Zdec ℓ S (σ w))
    have hzz : ∀ a, zr (Zdec ℓ S (σ w) a) * kap ℓ S x a *
        (zr (Zdec ℓ S (σ w) a) * kap ℓ S x a) = 1 := by
      intro a
      have hk1 : kap ℓ S x a * kap ℓ S x a = 1 := by
        rcases kap_pm ℓ S x a with h | h <;> rw [h] <;> norm_num
      calc zr (Zdec ℓ S (σ w) a) * kap ℓ S x a * (zr (Zdec ℓ S (σ w) a) * kap ℓ S x a) =
          (zr (Zdec ℓ S (σ w) a) * zr (Zdec ℓ S (σ w) a)) * (kap ℓ S x a * kap ℓ S x a) := by
            ring
        _ = 1 := by rw [zr_mul_self, hk1, one_mul]
    have hzz' : ∀ a, zr (zh a) * kap ℓ S x a * (zr (zh a) * kap ℓ S x a) = 1 := by
      intro a
      have hk1 : kap ℓ S x a * kap ℓ S x a = 1 := by
        rcases kap_pm ℓ S x a with h | h <;> rw [h] <;> norm_num
      calc zr (zh a) * kap ℓ S x a * (zr (zh a) * kap ℓ S x a) =
          (zr (zh a) * zr (zh a)) * (kap ℓ S x a * kap ℓ S x a) := by ring
        _ = 1 := by rw [zr_mul_self, hk1, one_mul]
    have hL := blockG_lipschitz hQ hpw hpw1 (clsOf ℓ S)
      (fun a => zr (Zdec ℓ S (σ w) a) * kap ℓ S x a) (fun a => zr (zh a) * kap ℓ S x a) hzz hzz'
    refine le_trans hL ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
    unfold dis
    rw [Finset.sum_filter]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro a _
    have hk0 : kap ℓ S x a ≠ 0 := by
      rcases kap_pm ℓ S x a with h | h <;> rw [h] <;> norm_num
    by_cases hza : Zdec ℓ S (σ w) a = zh a
    · rw [if_neg (by rw [hza]; exact not_not.mpr rfl), if_pos hza, mul_zero]
    · have hne : zr (Zdec ℓ S (σ w) a) * kap ℓ S x a ≠ zr (zh a) * kap ℓ S x a := by
        intro h
        apply hza
        have h' := mul_right_cancel₀ hk0 h
        cases h1 : Zdec ℓ S (σ w) a <;> cases h2 : zh a <;> simp [zr, h1, h2] at h' ⊢ <;>
          norm_num at h'
      rw [if_pos hne, if_neg hza, mul_one]
  -- stage 2 total
  have hstage2 : ∑ w, p w * ((∑ s, (postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s -
      estimator ℓ S pw Kh p σ k w s) ^ 2) / (Fintype.card (AddChar V ℂ) : ℝ)) ≤
      4 * ∑ x, layer ev pw k (nuX ℓ S p σ x) := by
    calc _ ≤ ∑ w, p w * ((∑ s, 4 * dis pw (Zdec ℓ S (σ w))
          (pathMaj k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)))) /
            (Fintype.card (AddChar V ℂ) : ℝ)) := by
          apply Finset.sum_le_sum; intro w _
          apply mul_le_mul_of_nonneg_left _ (hp w)
          apply div_le_div_of_nonneg_right _ hNV.le
          exact Finset.sum_le_sum (fun s _ => hlip w s)
      _ = ∑ x, ∑ z, nuX ℓ S p σ x z * (4 * dis pw z (pathMaj k (nuX ℓ S p σ x) z)) :=
          regroup ℓ S p σ (fun x z => 4 * dis pw z (pathMaj k (nuX ℓ S p σ x) z))
      _ = 4 * ∑ x, layer ev pw k (nuX ℓ S p σ x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          rw [← leaf_error pw k, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro z _
          ring
  -- the layer bound
  have hlayer : 4 * ∑ x, layer ev pw k (nuX ℓ S p σ x) ≤ η := by
    rcases hk with ⟨hB0, hk0⟩ | ⟨hk1, hkB⟩
    · -- zero entropy: every coordinate is determined at every transcript
      have hHm0 : Hm (fun z => ∑ x, nuX ℓ S p σ x z) = 0 := by
        have : Hm (fun z => ∑ x, nuX ℓ S p σ x z) / Real.log 2 = 0 := hB0
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hl.ne'
      have hsum := Hm_sum_le (fun x z => nuX ℓ S p σ x z) (fun x z => hnu x z)
      have heach : ∀ x, Hm (nuX ℓ S p σ x) = 0 := by
        intro x
        have hge : ∀ y, 0 ≤ Hm (nuX ℓ S p σ y) := fun y => Hm_nonneg (fun z => hnu y z)
        have hle : ∑ y, Hm (nuX ℓ S p σ y) ≤ 0 := by
          beta_reduce at hsum
          linarith
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hge y)).mp
          (le_antisymm hle (Finset.sum_nonneg (fun y _ => hge y))) x (Finset.mem_univ x)
        exact this
      have hk0' : k = 0 := hk0
      have hzero : ∀ x, layer ev pw k (nuX ℓ S p σ x) = 0 := by
        intro x
        rw [hk0']
        show lossMass ev pw (nuX ℓ S p σ x) = 0
        unfold lossMass
        apply Finset.sum_eq_zero; intro a _
        rw [zero_entropy_resolved (nuX ℓ S p σ x) (fun z => hnu x z) (heach x) a, mul_zero]
      rw [Finset.sum_eq_zero (fun x _ => hzero x), mul_zero]
      exact hη.le
    · have hk1' : 1 ≤ k := hk1
      have hkB' : 2 * B ≤ (k : ℝ) * η := hkB
      have hg := lem_greedy (f := ev) (pw := pw) hpw hpw1 (fun x z => nuX ℓ S p σ x z)
        (fun x z => hnu x z) k hk1'
      have hlk := hg.2.2.2
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1'
      have hb : ∑ x, layer ev pw k (nuX ℓ S p σ x) ≤ B / (2 * k) := hlk
      have : B / (2 * k) * 4 ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  refine ⟨?_, hk2, ?_, ?_, ?_, ?_⟩
  · -- mean-square error
    unfold mse
    calc ∑ w, p w * ((∑ s, (gPiece ℓ pw Kh (σ w) s - estimator ℓ S pw Kh p σ k w s) ^ 2) /
          (Fintype.card (AddChar V ℂ) : ℝ)) =
        ∑ w, p w * ((∑ s, (gPiece ℓ pw Kh (σ w) s -
          postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s) ^ 2) / (Fintype.card (AddChar V ℂ) : ℝ)) +
        ∑ w, p w * ((∑ s, (postMean (Lam ℓ S) (gPiece ℓ pw Kh (σ w)) s -
          estimator ℓ S pw Kh p σ k w s) ^ 2) / (Fintype.card (AddChar V ℂ) : ℝ)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro w _
          rw [hsplit w, add_div, mul_add]
      _ ≤ ∑ w, p w * η + 4 * ∑ x, layer ev pw k (nuX ℓ S p σ x) := by
          apply add_le_add _ hstage2
          exact Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hstage1 w) (hp w))
      _ ≤ 2 * η := by
          rw [← Finset.sum_mul, hp1, one_mul]
          linarith
  · intro w s s' z' hx hz
    rw [← hx]
    exact (pathMaj_congr k _ _ _ hz).1
  · intro w s a
    exact decode_from_reads ℓ S (σ w) (hσ w) s a
  · intro a
    exact (decSet_spec ℓ S a).1
  · intro w s
    refine (Finset.card_union_le _ _).trans ?_
    have hb := Finset.card_biUnion_le (s := pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s))
      (Zdec ℓ S (σ w))) (t := fun a => ({a, repOf ℓ S a} : Finset ι))
    have hpair : ∀ a ∈ pathCoords k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w)),
        ({a, repOf ℓ S a} : Finset ι).card ≤ 2 := fun a _ => Finset.card_le_two
    have hsum := Finset.sum_le_sum hpair
    rw [Finset.sum_const, smul_eq_mul] at hsum
    have hc := pathCoords_card k (nuX ℓ S p σ (Xread ℓ S (σ w) s)) (Zdec ℓ S (σ w))
    have hbu := le_trans hb hsum
    omega

end Assembly

end Nightfall.GEv6.Mix
