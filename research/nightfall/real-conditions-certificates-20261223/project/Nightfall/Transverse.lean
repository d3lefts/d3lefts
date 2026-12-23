import Nightfall.Saturation

/-!
# The Calculus of Structure, Theorem 13.8: transverse saturation

Rows `v : V`, each with its own variables `σ v`, live in `K[Σ v, σ v]`. For filtrations
`U v : ℕ → Ideal K[σ v]` and a family `H` of alternatives (finite sets of rows), the
transverse composite is

  `T(U)_r = ⋂_{E ∈ H} Σ_{Σ_{v∈E} i_v = r} ∏_{v ∈ E} U_{v,i_v}`.

With `U = J` (row obstruction filtrations) this is the right side of the transverse
composition law (Theorem 13.7, a written proof checked by Singular, not in Lean); with
`U = S` (differential powers) it is `I(X)^(r)` by Zariski–Nagata and the binomial
expansion (cited). `transverse_saturation_iff` is the criterion of Theorem 13.8:
for an antichain `H`, `T(J)_r = T(S)_r` iff
(a) `J_{v,i} = S_{v,i}` for `i ≤ r` and every row of an alternative with at least two rows,
(b) `J_{v,r} = S_{v,r}` for every singleton alternative `{v}`.

The converse is proved by evaluating every row except one or two at a point, which
reduces it to the two-row case of Theorem 12.3 (`mem_left_of_mul_mem_conv`). This replaces
the adapted-basis argument of the draft for this step.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false

namespace Nightfall.Calculus

variable {K : Type*} [Field K]

/-! ## The two-row step, element form -/

section TwoRow

variable {σ τ : Type*}

/-- If `x ⊗ v` lies in `Σ_{i+j=r} J^A_i J^B_j` and `v ∉ S^B_{r-i₀+1}` (with `J^B ⊆ S^B`),
then `x ∈ J^A_{i₀}`. -/
theorem mem_left_of_mul_mem_conv (JA : ℕ → Ideal (MvPolynomial σ K))
    (JB SB : ℕ → Ideal (MvPolynomial τ K)) (hJA : Antitone JA) (hSB : Antitone SB)
    (hJB : ∀ j, JB j ≤ SB j) (r i₀ : ℕ) (hi₀ : i₀ ≤ r) {v : MvPolynomial τ K} (hvn : v ∉ SB (r - i₀ + 1))
    {x : MvPolynomial σ K}
    (hx : rename (R := K) (Sum.inl : σ → σ ⊕ τ) x * rename (R := K) Sum.inr v ∈ conv JA JB r) :
    x ∈ JA i₀ := by
  obtain ⟨φ, hφv, hφker⟩ := exists_functional hvn
  have hterm : ∀ i ∈ Finset.range (r + 1), ∀ g ∈ Ideal.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)) (JA i) *
      Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (JB (r - i)),
      sideApply φ g ∈ JA i₀ := by
    intro i hi g hg
    by_cases hii : i₀ ≤ i
    · have h1 : g ∈ Ideal.map (rename (R := K) (Sum.inl : σ → σ ⊕ τ)) (JA i) :=
        Ideal.mul_le_left hg
      have h2 := sumToIter_mem_left (τ := τ) h1
      have h3 : coeffApply φ (sumToIter K σ τ g) ∈ JA i := coeffApply_mem_of_mem_map φ h2
      unfold sideApply
      exact hJA hii h3
    · have hr : r - i₀ + 1 ≤ r - i := by
        have := Finset.mem_range.mp hi; omega
      have hzero : sideApply φ g = 0 := by
        unfold sideApply
        apply coeffApply_eq_zero
        intro m
        have h1 : g ∈ Ideal.map (rename (R := K) (Sum.inr : τ → σ ⊕ τ)) (JB (r - i)) :=
          Ideal.mul_le_right hg
        exact hφker _ (hSB hr (hJB _ (sumToIter_coeff_mem_right h1 m)))
      rw [hzero]; exact (JA i₀).zero_mem
  have hLJ : ∀ g ∈ conv JA JB r, sideApply φ g ∈ JA i₀ := by
    intro g hg
    unfold conv at hg
    refine Submodule.iSup_induction _ (motive := fun g => sideApply φ g ∈ JA i₀) hg ?_ ?_ ?_
    · intro i g hg'
      refine Submodule.iSup_induction _ (motive := fun g => sideApply φ g ∈ JA i₀) hg' ?_ ?_ ?_
      · intro hi g hgi
        exact hterm i hi g hgi
      · rw [sideApply_zero]; exact (JA i₀).zero_mem
      · intro x y hx hy; rw [sideApply_add]; exact (JA i₀).add_mem hx hy
    · rw [sideApply_zero]; exact (JA i₀).zero_mem
    · intro x y hx hy; rw [sideApply_add]; exact (JA i₀).add_mem hx hy
  have h := hLJ _ hx
  rwa [sideApply_block, hφv, one_smul] at h

end TwoRow

/-! ## Transverse composites -/

section Transverse

variable {V : Type*} [Fintype V] [DecidableEq V] {σ : V → Type*}

/-- The embedding of row `v`. -/
noncomputable def emb (v : V) : MvPolynomial (σ v) K →ₐ[K] MvPolynomial (Σ v, σ v) K :=
  rename (Sigma.mk v)

/-- The `E`-component `Σ_{Σ_{v∈E} i_v = r} ∏_{v∈E} U_{v,i_v}`. -/
noncomputable def tcompE (E : Finset V) (U : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K)) (r : ℕ) :
    Ideal (MvPolynomial (Σ v, σ v) K) :=
  ⨆ (i : V → ℕ) (_ : ∑ v ∈ E, i v = r), ∏ v ∈ E, Ideal.map (emb v) (U v (i v))

/-- The transverse composite `T(U)_r = ⋂_{E∈H} (E-component)`. -/
noncomputable def tcomp (H : Finset (Finset V)) (U : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K))
    (r : ℕ) : Ideal (MvPolynomial (Σ v, σ v) K) :=
  ⨅ E ∈ H, tcompE E U r

theorem prod_ideal_mono {ι R : Type*} [CommSemiring R] (s : Finset ι) {f g : ι → Ideal R}
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Ideal.mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem tcomp_mono (H : Finset (Finset V)) {U U' : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K)}
    (h : ∀ v i, U v i ≤ U' v i) (r : ℕ) : tcomp H U r ≤ tcomp H U' r :=
  iInf₂_mono fun E _ => iSup₂_mono fun i _ =>
    prod_ideal_mono E fun v _ => Ideal.map_mono (h v (i v))

/-- A product over `E` whose factors are `⊤` except at `v₀` and `v₁`. -/
theorem prod_eq_two {ι R : Type*} [DecidableEq ι] [CommSemiring R] {E : Finset ι}
    {P : ι → Ideal R} {v₀ v₁ : ι} (h0 : v₀ ∈ E) (h1 : v₁ ∈ E) (hne : v₁ ≠ v₀)
    (htop : ∀ v ∈ E, v ≠ v₀ → v ≠ v₁ → P v = ⊤) : ∏ v ∈ E, P v = P v₀ * P v₁ := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h0]
  have h1' : v₁ ∈ E \ {v₀} := Finset.mem_sdiff.mpr ⟨h1, by simpa using hne⟩
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h1', Finset.prod_eq_one, mul_one]
  intro v hv
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hv
  rw [htop v hv.1.1 hv.1.2 hv.2, ← Ideal.one_eq_top]

theorem prod_eq_one_factor {ι R : Type*} [DecidableEq ι] [CommSemiring R] {E : Finset ι}
    {P : ι → Ideal R} {w : ι} (hw : w ∈ E) (htop : ∀ v ∈ E, v ≠ w → P v = ⊤) :
    ∏ v ∈ E, P v = P w := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hw, Finset.prod_eq_one, mul_one]
  intro v hv
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hv
  rw [htop v hv.1 hv.2, ← Ideal.one_eq_top]

theorem prod_le_two {ι R : Type*} [DecidableEq ι] [CommSemiring R] {E : Finset ι}
    {P : ι → Ideal R} {v₀ v₁ : ι} (h0 : v₀ ∈ E) (h1 : v₁ ∈ E) (hne : v₁ ≠ v₀) :
    ∏ v ∈ E, P v ≤ P v₀ * P v₁ := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h0]
  have h1' : v₁ ∈ E \ {v₀} := Finset.mem_sdiff.mpr ⟨h1, by simpa using hne⟩
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h1', ← mul_assoc]
  exact Ideal.mul_le_left

theorem prod_le_factor {ι R : Type*} [CommSemiring R] {E : Finset ι} {P : ι → Ideal R} {w : ι}
    (hw : w ∈ E) : ∏ v ∈ E, P v ≤ P w :=
  Ideal.prod_le_inf.trans (Finset.inf_le hw)

theorem map_emb_top {U : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K)} (hU0 : ∀ v, U v 0 = ⊤) (v : V) :
    Ideal.map (emb v) (U v 0) = ⊤ := by
  rw [hU0 v, Ideal.map_top]

variable {H : Finset (Finset V)} {J S : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K)}

/-- Elements built from one factor per row lie in `T(S)_r` (the construction in the
converse of Theorem 13.8). -/
theorem mem_tcompE_of_far (hS0 : ∀ v, S v 0 = ⊤) {E : Finset V} {r : ℕ} {w : V} (hw : w ∈ E)
    {t : MvPolynomial (σ w) K} (ht : t ∈ S w r) {f : MvPolynomial (Σ v, σ v) K}
    (hdvd : emb w t ∣ f) : f ∈ tcompE E S r := by
  classical
  refine Ideal.mem_of_dvd _ hdvd ?_
  have hsum : ∑ v ∈ E, (fun v => if v = w then r else 0) v = r := by
    simp [Finset.sum_ite_eq', hw]
  refine (le_iSup₂ (f := fun (i : V → ℕ) (_ : ∑ v ∈ E, i v = r) =>
    ∏ v ∈ E, Ideal.map (emb v) (S v (i v))) (fun v => if v = w then r else 0) hsum) ?_
  rw [prod_eq_one_factor hw (fun v _ hv => by simp only [hv, if_false]; exact map_emb_top hS0 v)]
  simp only [if_true]
  exact Ideal.mem_map_of_mem _ ht

/-! ### Evaluating all rows but two -/

section Eval2

variable (v₀ v₁ : V) (pt : ∀ v, σ v → K)

/-- Keep rows `v₀`, `v₁`; evaluate every other row `v` at `pt v`. -/
noncomputable def eval2 : MvPolynomial (Σ v, σ v) K →ₐ[K] MvPolynomial (σ v₀ ⊕ σ v₁) K :=
  aeval fun x => if h0 : x.1 = v₀ then X (Sum.inl (h0 ▸ x.2))
    else if h1 : x.1 = v₁ then X (Sum.inr (h1 ▸ x.2)) else C (pt x.1 x.2)

theorem eval2_emb_left : (eval2 v₀ v₁ pt).comp (emb v₀) = rename (R := K) Sum.inl := by
  apply MvPolynomial.algHom_ext; intro k; simp [eval2, emb]

theorem eval2_emb_right (hne : v₁ ≠ v₀) :
    (eval2 v₀ v₁ pt).comp (emb v₁) = rename (R := K) Sum.inr := by
  apply MvPolynomial.algHom_ext; intro k; simp [eval2, emb, hne]

theorem eval2_emb_other {v : V} (h0 : v ≠ v₀) (h1 : v ≠ v₁) (g : MvPolynomial (σ v) K) :
    eval2 v₀ v₁ pt (emb v g) = C (eval (pt v) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [eval2, emb]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp]; simp [eval2, emb, h0, h1]

end Eval2

section Eval1

variable (v₀ : V) (pt : ∀ v, σ v → K)

/-- Keep row `v₀`; evaluate every other row `v` at `pt v`. -/
noncomputable def eval1 : MvPolynomial (Σ v, σ v) K →ₐ[K] MvPolynomial (σ v₀) K :=
  aeval fun x => if h0 : x.1 = v₀ then X (h0 ▸ x.2) else C (pt x.1 x.2)

theorem eval1_emb_self : (eval1 v₀ pt).comp (emb v₀) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro k; simp [eval1, emb]

theorem eval1_emb_other {v : V} (h0 : v ≠ v₀) (g : MvPolynomial (σ v) K) :
    eval1 v₀ pt (emb v g) = C (eval (pt v) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [eval1, emb]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp]; simp [eval1, emb, h0]

end Eval1

theorem sum_eq_two {ι : Type*} [DecidableEq ι] {E : Finset ι} {f : ι → ℕ} {v₀ v₁ : ι}
    (h0 : v₀ ∈ E) (h1 : v₁ ∈ E) (hne : v₁ ≠ v₀)
    (hz : ∀ v ∈ E, v ≠ v₀ → v ≠ v₁ → f v = 0) : ∑ v ∈ E, f v = f v₀ + f v₁ := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h0]
  have h1' : v₁ ∈ E \ {v₀} := Finset.mem_sdiff.mpr ⟨h1, by simpa using hne⟩
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem h1', Finset.sum_eq_zero, add_zero]
  intro v hv
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hv
  exact hz v hv.1.1 hv.1.2 hv.2

/-- **Theorem 13.8, converse, for a row `v₀` sharing an alternative `E₀` with a row `v₁`.**
If `T(S)_r ⊆ T(J)_r` then `S_{v₀,i} ⊆ J_{v₀,i}` for every `i ≤ r`. -/
theorem transverse_pair (hJanti : ∀ v, Antitone (J v)) (hSanti : ∀ v, Antitone (S v))
    (hJS : ∀ v i, J v i ≤ S v i) (hS0 : ∀ v, S v 0 = ⊤)
    (hstrict : ∀ v ℓ, ∃ u ∈ S v ℓ, u ∉ S v (ℓ + 1))
    (hpt : ∀ v, ∃ a : σ v → K, ∀ i, 1 ≤ i → ∀ g ∈ J v i, eval a g = 0) {r : ℕ}
    (hnz : ∀ v, ∃ c : σ v → K, ∃ t ∈ S v r, eval c t ≠ 0)
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E')
    (hST : tcomp H S r ≤ tcomp H J r)
    {E₀ : Finset V} (hE₀ : E₀ ∈ H) {v₀ v₁ : V} (h0 : v₀ ∈ E₀) (h1 : v₁ ∈ E₀) (hne : v₁ ≠ v₀)
    {i : ℕ} (hi : i ≤ r) : S v₀ i ≤ J v₀ i := by
  classical
  choose a ha using hpt
  choose c t ht hct using hnz
  intro x hx
  obtain ⟨y, hy, hyn⟩ := hstrict v₁ (r - i)
  set T : MvPolynomial (Σ v, σ v) K := ∏ w ∈ Finset.univ \ E₀, emb w (t w) with hT
  set f : MvPolynomial (Σ v, σ v) K := emb v₀ x * emb v₁ y * T with hf
  -- `f ∈ T(S)_r`
  have hfS : f ∈ tcomp H S r := by
    simp only [tcomp, Submodule.mem_iInf]
    intro E hE
    by_cases hEE : E = E₀
    · subst hEE
      set i' : V → ℕ := fun v => if v = v₀ then i else if v = v₁ then r - i else 0 with hi'
      have hsum : ∑ v ∈ E, i' v = r := by
        rw [sum_eq_two h0 h1 hne (fun v _ hv0 hv1 => by simp [hi', hv0, hv1])]
        simp [hi', hne]; omega
      refine (le_iSup₂ (f := fun (i : V → ℕ) (_ : ∑ v ∈ E, i v = r) =>
        ∏ v ∈ E, Ideal.map (emb v) (S v (i v))) i' hsum) ?_
      rw [prod_eq_two h0 h1 hne (fun v _ hv0 hv1 => by
        simp only [hi', hv0, hv1, if_false]; exact map_emb_top hS0 v)]
      simp only [hi', if_true, hne, if_false]
      exact Ideal.mul_mem_right _ _
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hx) (Ideal.mem_map_of_mem _ hy))
    · have hnot : ¬ E ⊆ E₀ := fun hsub => hEE (hanti E hE E₀ hE₀ hsub)
      obtain ⟨w, hwE, hwE₀⟩ := Finset.not_subset.mp hnot
      refine mem_tcompE_of_far hS0 hwE (ht w) ?_
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwE₀⟩)) _
  -- so `f` lies in the `E₀`-component of `T(J)_r`
  have hfJ : f ∈ tcompE E₀ J r := by
    have := hST hfS
    simp only [tcomp, Submodule.mem_iInf] at this
    exact this E₀ hE₀
  set pt : ∀ v, σ v → K := fun v => if v ∈ E₀ then a v else c v with hpt'
  set ev := eval2 v₀ v₁ pt
  -- evaluation sends the `E₀`-component into the two-row composite
  have hmap : Ideal.map ev (tcompE E₀ J r) ≤ conv (J v₀) (J v₁) r := by
    unfold tcompE
    rw [Ideal.map_iSup]
    refine iSup_le fun i' => ?_
    rw [Ideal.map_iSup]
    refine iSup_le fun hsum => ?_
    by_cases hext : ∃ v ∈ E₀, v ≠ v₀ ∧ v ≠ v₁ ∧ 1 ≤ i' v
    · obtain ⟨v, hv, hv0, hv1, hiv⟩ := hext
      refine le_trans (Ideal.map_mono (prod_le_factor hv)) ?_
      have hbot : Ideal.map ev (Ideal.map (emb v) (J v (i' v))) = ⊥ := by
        rw [eq_bot_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap, Ideal.mem_comap, eval2_emb_other v₀ v₁ pt hv0 hv1]
        have : pt v = a v := by simp [hpt', hv]
        rw [this, ha v (i' v) hiv g hg, map_zero]
        exact Submodule.zero_mem _
      rw [hbot]; exact bot_le
    · push_neg at hext
      have hz : ∀ v ∈ E₀, v ≠ v₀ → v ≠ v₁ → i' v = 0 := fun v hv h0' h1' => by
        have := hext v hv h0' h1'; omega
      have hs2 := sum_eq_two h0 h1 hne hz
      rw [hsum] at hs2
      refine le_trans (Ideal.map_mono (prod_le_two h0 h1 hne)) ?_
      rw [Ideal.map_mul, map_map_algHom, map_map_algHom, eval2_emb_left,
        eval2_emb_right v₀ v₁ pt hne]
      have hr : r - i' v₀ = i' v₁ := by omega
      have hmem : i' v₀ ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      have := le_biSup (fun j => Ideal.map (rename (R := K) (Sum.inl : σ v₀ → σ v₀ ⊕ σ v₁))
        (J v₀ j) * Ideal.map (rename (R := K) (Sum.inr : σ v₁ → σ v₀ ⊕ σ v₁)) (J v₁ (r - j)))
        hmem
      rw [hr] at this
      exact this
  have hevf : ev f ∈ conv (J v₀) (J v₁) r := hmap (Ideal.mem_map_of_mem _ hfJ)
  -- compute `ev f`
  set κ : K := ∏ w ∈ Finset.univ \ E₀, eval (c w) (t w) with hκ
  have hκ0 : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => hct w
  have hevT : ev T = C κ := by
    rw [hT, map_prod, hκ, map_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwE₀ : w ∉ E₀ := (Finset.mem_sdiff.mp hw).2
    have hw0 : w ≠ v₀ := fun e => hwE₀ (e ▸ h0)
    have hw1 : w ≠ v₁ := fun e => hwE₀ (e ▸ h1)
    rw [eval2_emb_other v₀ v₁ pt hw0 hw1]
    simp [hpt', hwE₀]
  have hev : ev f = rename (R := K) Sum.inl x * rename (R := K) Sum.inr y * C κ := by
    rw [hf, map_mul, map_mul, hevT]
    rw [← AlgHom.comp_apply, eval2_emb_left, ← AlgHom.comp_apply (eval2 v₀ v₁ pt) (emb v₁),
      eval2_emb_right v₀ v₁ pt hne]
  have hxy : rename (R := K) (Sum.inl : σ v₀ → σ v₀ ⊕ σ v₁) x * rename (R := K) Sum.inr y ∈
      conv (J v₀) (J v₁) r := by
    have h2 := Ideal.mul_mem_left _ (C κ⁻¹) hevf
    rw [hev] at h2
    have e : C κ⁻¹ * (rename (R := K) Sum.inl x * rename (R := K) Sum.inr y * C κ) =
        rename (R := K) (Sum.inl : σ v₀ → σ v₀ ⊕ σ v₁) x * rename (R := K) Sum.inr y := by
      rw [mul_comm, mul_assoc, ← C_mul, mul_inv_cancel₀ hκ0, C_1, mul_one]
    rwa [e] at h2
  exact mem_left_of_mul_mem_conv (J v₀) (J v₁) (S v₁) (hJanti v₀) (hSanti v₁) (hJS v₁) r i hi
    hyn hxy

/-- **Theorem 13.8, converse, for a singleton alternative `{v₀}`.** -/
theorem transverse_single (hS0 : ∀ v, S v 0 = ⊤) {r : ℕ}
    (hnz : ∀ v, ∃ c : σ v → K, ∃ t ∈ S v r, eval c t ≠ 0)
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E')
    (hST : tcomp H S r ≤ tcomp H J r) {v₀ : V} (hE₀ : {v₀} ∈ H) : S v₀ r ≤ J v₀ r := by
  classical
  choose c t ht hct using hnz
  intro x hx
  set T : MvPolynomial (Σ v, σ v) K := ∏ w ∈ Finset.univ \ {v₀}, emb w (t w) with hT
  set f : MvPolynomial (Σ v, σ v) K := emb v₀ x * T with hf
  have hfS : f ∈ tcomp H S r := by
    simp only [tcomp, Submodule.mem_iInf]
    intro E hE
    by_cases hEE : E = {v₀}
    · subst hEE
      have hsum : ∑ v ∈ ({v₀} : Finset V), (fun _ => r) v = r := by simp
      refine (le_iSup₂ (f := fun (i : V → ℕ) (_ : ∑ v ∈ ({v₀} : Finset V), i v = r) =>
        ∏ v ∈ ({v₀} : Finset V), Ideal.map (emb v) (S v (i v))) (fun _ => r) hsum) ?_
      rw [Finset.prod_singleton]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)
    · have hnot : ¬ E ⊆ {v₀} := fun hsub => hEE (hanti E hE {v₀} hE₀ hsub)
      obtain ⟨w, hwE, hwE₀⟩ := Finset.not_subset.mp hnot
      refine mem_tcompE_of_far hS0 hwE (ht w) ?_
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwE₀⟩)) _
  have hfJ : f ∈ tcompE {v₀} J r := by
    have := hST hfS
    simp only [tcomp, Submodule.mem_iInf] at this
    exact this {v₀} hE₀
  set ev := eval1 v₀ c
  have hmap : Ideal.map ev (tcompE {v₀} J r) ≤ J v₀ r := by
    unfold tcompE
    rw [Ideal.map_iSup]
    refine iSup_le fun i' => ?_
    rw [Ideal.map_iSup]
    refine iSup_le fun hsum => ?_
    rw [Finset.sum_singleton] at hsum
    rw [Finset.prod_singleton, map_map_algHom, eval1_emb_self, hsum]
    exact le_of_eq (Ideal.map_id _)
  have hevf : ev f ∈ J v₀ r := hmap (Ideal.mem_map_of_mem _ hfJ)
  set κ : K := ∏ w ∈ Finset.univ \ {v₀}, eval (c w) (t w) with hκ
  have hκ0 : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => hct w
  have hevT : ev T = C κ := by
    rw [hT, map_prod, hκ, map_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw0 : w ≠ v₀ := by simpa using (Finset.mem_sdiff.mp hw).2
    rw [eval1_emb_other v₀ c hw0]
  have hev : ev f = x * C κ := by
    rw [hf, map_mul, hevT, ← AlgHom.comp_apply, eval1_emb_self, AlgHom.id_apply]
  have h2 := Ideal.mul_mem_left _ (C κ⁻¹) hevf
  rw [hev] at h2
  have e : C κ⁻¹ * (x * C κ) = x := by
    rw [mul_comm, mul_assoc, ← C_mul, mul_inv_cancel₀ hκ0, C_1, mul_one]
  rwa [e] at h2

/-- **Theorem 13.8 (transverse saturation), the criterion.** For an antichain `H` of
alternatives, `T(J)_r = T(S)_r` iff (a) `J_{v,i} = S_{v,i}` for `i ≤ r` for every row of an
alternative with at least two rows, and (b) `J_{v,r} = S_{v,r}` for every singleton
alternative `{v}`. -/
theorem transverse_saturation_iff (hJanti : ∀ v, Antitone (J v))
    (hSanti : ∀ v, Antitone (S v)) (hJS : ∀ v i, J v i ≤ S v i) (hS0 : ∀ v, S v 0 = ⊤)
    (hstrict : ∀ v ℓ, ∃ u ∈ S v ℓ, u ∉ S v (ℓ + 1))
    (hpt : ∀ v, ∃ a : σ v → K, ∀ i, 1 ≤ i → ∀ g ∈ J v i, eval a g = 0) (r : ℕ)
    (hnz : ∀ v, ∃ c : σ v → K, ∃ t ∈ S v r, eval c t ≠ 0)
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E') :
    tcomp H J r = tcomp H S r ↔
      (∀ E ∈ H, 2 ≤ E.card → ∀ v ∈ E, ∀ i ≤ r, J v i = S v i) ∧
        (∀ v, {v} ∈ H → J v r = S v r) := by
  classical
  constructor
  · intro h
    refine ⟨fun E hE hc v hv i hi => ?_, fun v hv => ?_⟩
    · obtain ⟨v₁, hv₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < E.card) v
      exact le_antisymm (hJS v i)
        (transverse_pair hJanti hSanti hJS hS0 hstrict hpt hnz hanti h.symm.le hE hv hv₁ hne hi)
    · exact le_antisymm (hJS v r) (transverse_single hS0 hnz hanti h.symm.le hv)
  · rintro ⟨ha, hb⟩
    unfold tcomp
    refine iInf_congr fun E => iInf_congr fun hE => ?_
    unfold tcompE
    refine iSup_congr fun i => iSup_congr fun hsum => Finset.prod_congr rfl fun v hv => ?_
    by_cases hc : 2 ≤ E.card
    · have hle : i v ≤ r := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      rw [ha E hE hc v hv (i v) hle]
    · have hpos : 0 < E.card := Finset.card_pos.mpr ⟨v, hv⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show E.card = 1 by omega)
      subst hu
      rw [Finset.mem_singleton] at hv
      subst hv
      rw [Finset.sum_singleton] at hsum
      rw [hsum, hb _ hE]

end Transverse


/-! ## Theorem 13.8 for rows of affine codes -/

section Codes

variable [CharZero K] [DecidableEq K] {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℕ}
  {ι : V → Type*} [∀ v, Fintype (ι v)]

theorem exists_eval_ne_zero {W : Type*} {t : MvPolynomial W K} (ht : t ≠ 0) :
    ∃ c : W → K, eval c t ≠ 0 := by
  by_contra h
  push_neg at h
  exact ht (MvPolynomial.funext fun x => by simp [h x])

/-- **Theorem 13.8 for rows `(A_v, Φ_v)` of affine codes.** Char 0, every `A_v` nonempty with
`I(A_v) ≠ 0`, `H` an antichain. Then `T(J)_r = T(S)_r` iff (a) and (b). By Theorem 13.7
`T(J)_r = J_r(X)`, and by Zariski–Nagata with the binomial expansion `T(S)_r = I(X)^(r)`. -/
theorem transverse_saturation_codes (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K)
    (hφ : ∀ v, IsAffineCode (φ v)) (A : ∀ v, Set (Fin (p v) → K)) (hA : ∀ v, (A v).Nonempty)
    (hI : ∀ v, vanishingIdeal (A v) ≠ ⊥) (H : Finset (Finset V))
    (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E') (r : ℕ) :
    tcomp H (fun v => obstruction (φ v) (A v)) r = tcomp H (fun v => diffPow (A v)) r ↔
      (∀ E ∈ H, 2 ≤ E.card → ∀ v ∈ E, ∀ i ≤ r, obstruction (φ v) (A v) i = diffPow (A v) i) ∧
        (∀ v, {v} ∈ H → obstruction (φ v) (A v) r = diffPow (A v) r) := by
  refine transverse_saturation_iff (fun v => obstruction_antitone (φ v) (A v))
    (fun v => diffPow_antitone (A v)) (fun v i => obstruction_le_diffPow (φ v) (hφ v) (A v) i)
    (fun v => diffPow_zero (A v)) (fun v ℓ => diffPow_strict (hA v) (hI v) ℓ) ?_ r ?_ hanti
  · intro v
    refine ⟨(hA v).some, fun i hi g hg => ?_⟩
    have h1 := diffPow_antitone (A v) hi (obstruction_le_diffPow (φ v) (hφ v) (A v) i hg)
    rw [diffPow_one, mem_vanishingIdeal] at h1
    exact h1 _ (hA v).some_mem
  · intro v
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hI v)
    obtain ⟨c, hc⟩ := exists_eval_ne_zero (pow_ne_zero r hg0)
    exact ⟨c, g ^ r, pow_mem_diffPow (by rw [diffPow_one]; exact hg) r, hc⟩

/-- The inclusion `T(J)_r ⊆ T(S)_r`, so `J_r(X) ⊆ I(X)^(r)` given Theorem 13.7. -/
theorem transverse_le_codes (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K)
    (hφ : ∀ v, IsAffineCode (φ v)) (A : ∀ v, Set (Fin (p v) → K)) (H : Finset (Finset V))
    (r : ℕ) :
    tcomp H (fun v => obstruction (φ v) (A v)) r ≤ tcomp H (fun v => diffPow (A v)) r :=
  tcomp_mono H (fun v i => obstruction_le_diffPow (φ v) (hφ v) (A v) i) r

end Codes

section CodesReg

variable [Infinite K] [DecidableEq K] {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℕ}
  {ι : V → Type*} [∀ v, Fintype (ι v)]

theorem exists_eval_ne_zero_inf {W : Type*} {t : MvPolynomial W K} (ht : t ≠ 0) :
    ∃ c : W → K, eval c t ≠ 0 := by
  by_contra h
  push_neg at h
  exact ht (MvPolynomial.funext fun x => by simp [h x])

/-- **Theorem 6.9 for rows of affine codes, any infinite field, under (REG) for every row.** -/
theorem transverse_saturation_codes_reg (φ : ∀ v, ι v → MvPolynomial (Fin (p v)) K)
    (hφ : ∀ v, IsAffineCode (φ v)) (A : ∀ v, Set (Fin (p v) → K)) (hR : ∀ v, REGProp (A v))
    (H : Finset (Finset V)) (hanti : ∀ E ∈ H, ∀ E' ∈ H, E ⊆ E' → E = E') (r : ℕ) :
    tcomp H (fun v => obstruction (φ v) (A v)) r = tcomp H (fun v => diffPow (A v)) r ↔
      (∀ E ∈ H, 2 ≤ E.card → ∀ v ∈ E, ∀ i ≤ r, obstruction (φ v) (A v) i = diffPow (A v) i) ∧
        (∀ v, {v} ∈ H → obstruction (φ v) (A v) r = diffPow (A v) r) := by
  have hA : ∀ v, (A v).Nonempty := fun v => (hR v).nonempty
  have hI : ∀ v, vanishingIdeal (A v) ≠ ⊥ := fun v => (hR v).ne_bot
  refine transverse_saturation_iff (fun v => obstruction_antitone (φ v) (A v))
    (fun v => diffPow_antitone (A v)) (fun v i => obstruction_le_diffPow (φ v) (hφ v) (A v) i)
    (fun v => diffPow_zero (A v)) (fun v ℓ => diffPow_strict_reg (hR v) ℓ) ?_ r ?_ hanti
  · intro v
    refine ⟨(hA v).some, fun i hi g hg => ?_⟩
    have h1 := diffPow_antitone (A v) hi (obstruction_le_diffPow (φ v) (hφ v) (A v) i hg)
    rw [diffPow_one, mem_vanishingIdeal] at h1
    exact h1 _ (hA v).some_mem
  · intro v
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hI v)
    obtain ⟨c, hc⟩ := exists_eval_ne_zero_inf (pow_ne_zero r hg0)
    exact ⟨c, g ^ r, pow_mem_diffPow (by rw [diffPow_one]; exact hg) r, hc⟩

end CodesReg

end Nightfall.Calculus
