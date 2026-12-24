import Nightfall.TransverseComp

/-!
# The transversal law (v3 Theorem 6.3) and orders over transversals (Corollary 6.5)

Rows `v : Fin n` with variables `σ v`, ideals `I v ⊆ K[σ v]`, and a family `H` of finite sets of
rows. Over any field,

  `⋂_{E∈H} Σ_{v∈E} I_v R = Σ_{T ∈ Tr(H)} ∏_{v∈T} I_v R`        (`transversal_law`)

with `Tr(H)` the inclusion-minimal transversals (`minTransversals`). The proof is the
direct-sum decomposition of the text: complements `K[σ v] = I_v ⊕ C_v` give commuting
projections `T_S = ⊗_{v∈S} p_v ⊗ ⊗_{v∉S} q_v` (`tensorSection`), summing to the identity; `T_S`
kills `I_v R` for `v ∉ S` and lands in `∏_{v∈S} I_v R`.

`transversal_law_sets`: for sets `Y_v` over an infinite field,
`I(Z(H,Y)) = Σ_{T∈Tr(H)} ∏_{v∈T} I(Y_v)`. Over a finite field this set form fails
(the example of Remark 6.8: `I({0} × F₂) = (a₁, a₂² + a₂)`), because `I(K^m) ≠ 0`.

`transversal_orders` (**Corollary 6.5**): along any arc, the order of the left side is
`min_{T∈Tr(H)} Σ_{v∈T} ord I_v`.
-/

open MvPolynomial Nightfall.Recoverability Nightfall.Composition

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Nightfall.Calculus

variable {K : Type} [Field K] {n : ℕ} {σ : Fin n → Type}

/-- `T` meets every alternative. -/
def IsTransversal (H : Finset (Finset (Fin n))) (T : Finset (Fin n)) : Prop :=
  ∀ E ∈ H, (T ∩ E).Nonempty

/-- The blocker: inclusion-minimal transversals. -/
noncomputable def minTransversals (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun T => IsTransversal H T ∧ ∀ T' ⊆ T, IsTransversal H T' → T' = T

theorem exists_minTransversal_le (H : Finset (Finset (Fin n))) {S : Finset (Fin n)}
    (hS : IsTransversal H S) : ∃ T ∈ minTransversals H, T ⊆ S := by
  classical
  have hne : (S.powerset.filter (IsTransversal H)).Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hS⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  refine ⟨T, ?_, hT.1⟩
  simp only [minTransversals, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hT.2, fun T' hT' htr => ?_⟩
  have := hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT'.trans hT.1), htr⟩)
  exact Finset.eq_of_subset_of_card_le hT' this

/-- Extended row ideal `I_v R`. -/
noncomputable def ext (I : ∀ v, Ideal (MvPolynomial (σ v) K)) (v : Fin n) :
    Ideal (MvPolynomial (Σ v, σ v) K) := Ideal.map (rowEmb (K := K) v) (I v)

theorem prod_rowEmb_update [DecidableEq (Fin n)] (g : ∀ v, MvPolynomial (σ v) K) (a : Fin n)
    (x : MvPolynomial (σ a) K) :
    ∏ v, rowEmb (K := K) v (Function.update g a (x * g a) v) =
      rowEmb (K := K) a x * ∏ v, rowEmb (K := K) v (g v) := by
  have hF : (fun v => rowEmb (K := K) v (Function.update g a (x * g a) v)) =
      Function.update (fun v => rowEmb (K := K) v (g v)) a
        (rowEmb (K := K) a x * rowEmb (K := K) a (g a)) := by
    funext v
    by_cases hva : v = a
    · subst hva; simp [map_mul]
    · simp [Function.update_of_ne hva]
  rw [hF, Finset.prod_update_of_mem (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ (fun v => rowEmb (K := K) v (g v)) (Finset.mem_univ a),
    mul_assoc, Finset.sdiff_singleton_eq_erase]

/-- If a linear map on pure tensors vanishes as soon as row `a`'s factor lies in `I a`, it
vanishes on `I_a R`. -/
theorem tensorSection_eq_zero_of_ext [DecidableEq (Fin n)] {ι : Fin n → Type}
    (s : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (ι v) K) (I : ∀ v, Ideal (MvPolynomial (σ v) K))
    (a : Fin n) (ha : ∀ y ∈ I a, s a y = 0) :
    ∀ x ∈ ext I a, tensorSection s x = 0 := by
  intro x hx
  have key : ∀ q : MvPolynomial (Σ v, σ v) K, ∀ y ∈ I a,
      tensorSection s (q * rowEmb (K := K) a y) = 0 := by
    intro q y hy
    induction q using MvPolynomial.induction_on' with
    | monomial u c =>
      rw [monomial_eq_prod_rowEmb (K := K) u c, mul_assoc, mul_comm (∏ v, _) _,
        ← prod_rowEmb_update, ← smul_eq_C_mul, map_smul, tensorSection_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ a)]
      · simp
      · rw [Function.update_self, ha _ (Ideal.mul_mem_right _ _ hy), map_zero]
    | add q₁ q₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  have : ∀ x ∈ ext I a, ∀ q : MvPolynomial (Σ v, σ v) K, tensorSection s (q * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨y, hy, rfl⟩ := hp
      intro q; exact key q y hy
    | zero => intro q; simp
    | add x y _ _ hx hy => intro q; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc]; exact hx (q * b)
  have := this x hx 1
  rwa [one_mul] at this

/-- **Theorem 6.3 (transversal law).** Over any field, for any row ideals. -/
theorem transversal_law (I : ∀ v, Ideal (MvPolynomial (σ v) K)) (H : Finset (Finset (Fin n))) :
    ⨅ E ∈ H, ⨆ v ∈ E, ext I v = ⨆ T ∈ minTransversals H, ∏ v ∈ T, ext I v := by
  classical
  apply le_antisymm
  · -- projections
    have hc : ∀ v, ∃ C : Submodule K (MvPolynomial (σ v) K),
        IsCompl ((I v).restrictScalars K) C := fun v => Submodule.exists_isCompl _
    choose C hC using hc
    let p : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (σ v) K := fun v =>
      ((I v).restrictScalars K).projection (C v) (hC v)
    let q : ∀ v, MvPolynomial (σ v) K →ₗ[K] MvPolynomial (σ v) K := fun v =>
      (C v).projection ((I v).restrictScalars K) (hC v).symm
    have hp : ∀ v y, p v y ∈ I v := by
      intro v y
      have := Submodule.projection_apply_mem (hC v) y
      exact this
    have hq : ∀ v, ∀ y ∈ I v, q v y = 0 := by
      intro v y hy
      have : y ∈ (I v).restrictScalars K := hy
      exact (Submodule.projection_apply_eq_zero_iff (hC v).symm).mpr this
    have hpq : ∀ v y, p v y + q v y = y := by
      intro v y
      exact Submodule.projection_add_projection_eq_self (hC v) y
    let T : Finset (Fin n) → MvPolynomial (Σ v, σ v) K →ₗ[K] MvPolynomial (Σ v, σ v) K :=
      fun S => tensorSection fun v => if v ∈ S then p v else q v
    -- (1) the projections sum to the identity
    have hsum : ∀ f, ∑ S ∈ Finset.univ.powerset, T S f = f := by
      intro f
      have : (∑ S ∈ Finset.univ.powerset, T S) = LinearMap.id := by
        apply (basisMonomials (Σ v, σ v) K).ext
        intro m
        simp only [coe_basisMonomials, LinearMap.sum_apply, LinearMap.id_apply,
          T, tensorSection_monomial, one_smul]
        conv_rhs => rw [monomial_eq_prod_rowEmb (K := K) m 1, map_one, one_mul]
        conv_rhs =>
          arg 2; ext v
          rw [← hpq v (monomial (m.split v) 1), map_add]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hite : ∀ v, rowEmb (K := K) v ((if v ∈ S then p v else q v) (monomial (m.split v) 1)) =
            if v ∈ S then rowEmb (K := K) v (p v (monomial (m.split v) 1))
            else rowEmb (K := K) v (q v (monomial (m.split v) 1)) := by
          intro v; split_ifs <;> rfl
        simp_rw [hite]
        rw [Finset.prod_ite]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1
        congr 1
        ext v; simp
      have h := LinearMap.congr_fun this f
      rwa [LinearMap.sum_apply] at h
    -- (2) `T S` lands in `∏_{v∈S} I_v R`
    have himg : ∀ S f, T S f ∈ ∏ v ∈ S, ext I v := by
      intro S f
      induction f using MvPolynomial.induction_on' with
      | monomial u c =>
        simp only [T, tensorSection_monomial]
        refine Submodule.smul_of_tower_mem _ c ?_
        rw [← Finset.prod_mul_prod_compl S]
        refine Ideal.mul_mem_right _ _ (Ideal.prod_mem_prod fun v hv => ?_)
        rw [if_pos hv]
        exact Ideal.mem_map_of_mem _ (hp v _)
      | add f g hf hg => rw [map_add]; exact Ideal.add_mem _ hf hg
    -- (3) assemble
    intro f hf
    rw [← hsum f]
    refine Submodule.sum_mem _ fun S _ => ?_
    by_cases hS : IsTransversal H S
    · obtain ⟨T₀, hT₀, hsub⟩ := exists_minTransversal_le H hS
      refine (le_iSup₂ (f := fun T (_ : T ∈ minTransversals H) => ∏ v ∈ T, ext I v) T₀ hT₀) ?_
      have : ∏ v ∈ S, ext I v ≤ ∏ v ∈ T₀, ext I v := by
        rw [← Finset.prod_sdiff hsub]
        exact Ideal.mul_le_right
      exact this (himg S f)
    · simp only [IsTransversal, not_forall, exists_prop] at hS
      obtain ⟨E, hE, hdisj⟩ := hS
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hfE := (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hf) E)) hE
      have : T S f = 0 := by
        refine Submodule.iSup_induction (motive := fun x => T S x = 0) _ hfE (fun v x hx => ?_)
          (by simp) (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
        refine Submodule.iSup_induction (motive := fun x => T S x = 0) _ hx (fun hv x hx => ?_)
          (by simp) (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
        have hvS : v ∉ S := fun h => by
          have : v ∈ S ∩ E := Finset.mem_inter.mpr ⟨h, hv⟩
          rw [hdisj] at this; exact absurd this (Finset.notMem_empty v)
        refine tensorSection_eq_zero_of_ext _ I v (fun y hy => ?_) x hx
        simp only [if_neg hvS]
        exact hq v y hy
      rw [this]; exact Ideal.zero_mem _
  · refine iSup₂_le fun T hT => le_iInf₂ fun E hE => ?_
    simp only [minTransversals, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨v, hv⟩ := hT.1 E hE
    rw [Finset.mem_inter] at hv
    exact le_trans (prod_le_factor hv.1) (le_biSup (fun v => ext I v) hv.2)

/-! ## The set form over an infinite field -/

section Sets

variable [DecidableEq K]

theorem multiConv_one (U : ∀ v, ℕ → Ideal (MvPolynomial (σ v) K)) (hU : ∀ v, U v 0 = ⊤) :
    multiConv U 1 = ⨆ w, Ideal.map (rowEmb (K := K) w) (U w 1) := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra h; push_neg at h; simp [h] at hf
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ w)
    rw [hf] at hsplit
    have hw1 : f w = 1 := by omega
    have hoth : ∀ v, v ≠ w → f v = 0 := by
      intro v hv
      have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
      omega
    refine le_trans ?_ (le_iSup (fun w => Ideal.map (rowEmb (K := K) w) (U w 1)) w)
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), hw1]
    exact Ideal.mul_le_left
  · refine iSup_le fun w => ?_
    refine le_trans ?_ (le_iSup₂ (f := fun (f : Fin n → ℕ) (_ : ∑ k, f k = 1) =>
      ∏ k, Ideal.map (rowEmb (K := K) k) (U k (f k))) (Pi.single w 1) (by simp))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    rw [Finset.prod_eq_one (fun v hv => by
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hv).1, hU, Ideal.map_top, Ideal.one_eq_top]),
      mul_one, Pi.single_eq_same]

/-- Identity codes. -/
noncomputable def idCode (v : Fin n) : σ v → MvPolynomial (σ v) K := fun j => X j

theorem encode_idCode {τ : Type} (a : τ → K) : encode (fun j : τ => (X j : MvPolynomial τ K)) a = a := by
  funext j; simp [encode]

theorem obstruction_idCode_one {τ : Type} [Fintype τ] (A : Set (τ → K)) :
    obstruction (fun j : τ => (X j : MvPolynomial τ K)) A 1 = vanishingIdeal A := by
  refine obstruction_one _ (fun f => ⟨f, ?_⟩) A
  rw [show (aeval (R := K) fun j : τ => (X j : MvPolynomial τ K)) = AlgHom.id K _ from
    MvPolynomial.algHom_ext fun j => by simp]
  rfl

theorem multiCode_idCode [∀ v, Fintype (σ v)] :
    multiCode (fun v => idCode (K := K) (σ := σ) v) = fun x => X x := by
  funext x; simp [multiCode, idCode, rowEmb]

/-- `I(X_E) = Σ_{v∈E} I(Y_v) R` over an infinite field (Lemma 4.2, several rows). -/
theorem vanishingIdeal_piProd_alt [Infinite K] [∀ v, Fintype (σ v)] (Y : ∀ v, Set (σ v → K))
    (E : Finset (Fin n)) :
    vanishingIdeal (piProd (altSet Y E)) = ⨆ v ∈ E, ext (fun v => vanishingIdeal (Y v)) v := by
  classical
  have h1 := obstruction_multi n (fun v => idCode (K := K) (σ := σ) v) (altSet Y E) 1
  rw [multiCode_idCode, obstruction_idCode_one] at h1
  rw [h1, multiConv_one _ (fun v => obstruction_zero _ _)]
  apply le_antisymm
  · refine iSup_le fun w => ?_
    by_cases hw : w ∈ E
    · refine le_trans ?_ (le_biSup (fun v => ext (fun v => vanishingIdeal (Y v)) v) hw)
      simp only [ext]
      rw [show obstruction (idCode (K := K) (σ := σ) w) (altSet Y E w) 1 =
        vanishingIdeal (altSet Y E w) from obstruction_idCode_one _, altSet, if_pos hw]
    · rw [show altSet Y E w = Set.univ by simp [altSet, hw], obstruction_univ_eq_bot _ le_rfl,
        Ideal.map_bot]
      exact bot_le
  · refine iSup₂_le fun w hw => le_trans ?_ (le_iSup (fun w => Ideal.map (rowEmb (K := K) w)
      (obstruction (idCode (K := K) (σ := σ) w) (altSet Y E w) 1)) w)
    simp only [ext]
    rw [show obstruction (idCode (K := K) (σ := σ) w) (altSet Y E w) 1 =
      vanishingIdeal (altSet Y E w) from obstruction_idCode_one _, altSet, if_pos hw]

theorem vanishingIdeal_biUnion {τ : Type} (H : Finset (Finset (Fin n))) (Y : Finset (Fin n) → Set (τ → K)) :
    vanishingIdeal (⋃ E ∈ H, Y E) = ⨅ E ∈ H, vanishingIdeal (Y E) := by
  ext f
  simp only [mem_vanishingIdeal, Ideal.mem_iInf, Set.mem_iUnion]
  constructor
  · intro h E hE a ha; exact h a ⟨E, hE, ha⟩
  · rintro h a ⟨E, hE, ha⟩; exact h E hE a ha

/-- **Theorem 6.3, set form.** Over an infinite field, `I(Z(H,Y)) = Σ_{T∈Tr(H)} ∏_{v∈T} I(Y_v)`. -/
theorem transversal_law_sets [Infinite K] [∀ v, Fintype (σ v)] (Y : ∀ v, Set (σ v → K))
    (H : Finset (Finset (Fin n))) :
    vanishingIdeal (transSet H Y) =
      ⨆ T ∈ minTransversals H, ∏ v ∈ T, ext (fun v => vanishingIdeal (Y v)) v := by
  rw [← transversal_law, transSet, vanishingIdeal_biUnion]
  simp_rw [vanishingIdeal_piProd_alt]

end Sets

/-! ## Corollary 6.5 -/

/-- **Corollary 6.5 (orders over transversals).** Along any arc `ψ`, the order of
`⋂_{E∈H} Σ_{v∈E} I_v R` is `min_{T∈Tr(H)} Σ_{v∈T} ord_{ψ_v} I_v`, `ψ_v` the restriction to row
`v`. With `transversal_law_sets` this is the order of `I(Z(H,Y))` over an infinite field. -/
theorem transversal_orders (I : ∀ v, Ideal (MvPolynomial (σ v) K)) (H : Finset (Finset (Fin n)))
    (ψ : MvPolynomial (Σ v, σ v) K →+* PowerSeries K) :
    idealOrder ψ (⨅ E ∈ H, ⨆ v ∈ E, ext I v) =
      ⨅ T ∈ minTransversals H, ∑ v ∈ T, idealOrder (ψ.comp (rowEmb (K := K) v).toRingHom) (I v) := by
  rw [transversal_law, idealOrder_sum_prod]
  simp only [ext]
  congr 1; ext T; congr 1; ext _
  refine Finset.sum_congr rfl fun v _ => ?_
  exact idealOrder_map ψ (rowEmb (K := K) v).toRingHom (I v)

end Nightfall.Calculus
