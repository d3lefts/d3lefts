import CMS5
import DRP94

/-! # Monograph Section 5: proofs -/

open scoped Matrix ComplexOrder

namespace Nightfall.Monograph

open Nightfall.Realization

/-! ### The ledger -/

theorem finrank_quot' {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A B : Submodule K V} (h : A ≤ B) :
    (Module.finrank K (↥B ⧸ A.submoduleOf B) : ℤ) = Module.finrank K B - Module.finrank K A := by
  have h1 := Submodule.finrank_quotient_add_finrank (A.submoduleOf B)
  have h2 := (Submodule.submoduleOfEquivOfLe h).finrank_eq
  omega

theorem proof_5_ledger : claim_5_ledger := by
  intro K X Y Z _ _ _ _ _ _ _ M N
  refine ⟨⟨fun h x hx => ?_, fun h x x' hx => ?_⟩, fun B => ⟨fun x hx => ?_, ?_⟩, ?_, fun hfd => ?_⟩
  · have := h x 0 (by rw [LinearMap.mem_ker.1 hx, map_zero])
    rwa [map_zero] at this
  · have h1 : x - x' ∈ LinearMap.ker M := by rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    have h2 := LinearMap.mem_ker.1 (h h1)
    rwa [map_sub, sub_eq_zero] at h2
  · rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩; exact ⟨x, hy, rfl⟩
  · intro L L'
    let i : (X ⧸ (L ⊓ L')) →ₗ[K] (X ⧸ L) × (X ⧸ L') :=
      (L ⊓ L').liftQ (L.mkQ.prod (-L'.mkQ)) (by
        intro x hx
        rw [LinearMap.mem_ker]
        exact Prod.ext ((Submodule.Quotient.mk_eq_zero L).2 hx.1)
          (neg_eq_zero.2 ((Submodule.Quotient.mk_eq_zero L').2 hx.2)))
    let s : (X ⧸ L) × (X ⧸ L') →ₗ[K] (X ⧸ (L ⊔ L')) :=
      (Submodule.factor (le_sup_left : L ≤ L ⊔ L')).coprod
        (Submodule.factor (le_sup_right : L' ≤ L ⊔ L'))
    have hi : ∀ x, i (Submodule.Quotient.mk x) =
        (Submodule.Quotient.mk x, Submodule.Quotient.mk (-x)) := fun x => rfl
    have hs : ∀ x y, s (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
        Submodule.Quotient.mk (x + y) := fun x y => rfl
    refine ⟨i, s, hi, hs, ?_, ?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [hi, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨hq.1, neg_mem_iff.1 hq.2⟩
    · rintro ⟨a, b⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [hs, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro h
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
        refine ⟨Submodule.Quotient.mk (x - u), ?_⟩
        rw [hi]
        refine Prod.ext ((Submodule.Quotient.eq L).2 ?_) ((Submodule.Quotient.eq L').2 ?_)
        · rw [sub_sub_cancel_left]; exact L.neg_mem hu
        · have : -(x - u) - y = -v := by
            have : v = x + y - u := by rw [← huv]; abel
            rw [this]; abel
          rw [this]; exact L'.neg_mem hv
      · rintro ⟨q, hq⟩
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [hi] at hq
        have h1 := (Submodule.Quotient.eq L).1 (Prod.ext_iff.1 hq).1
        have h2 := (Submodule.Quotient.eq L').1 (Prod.ext_iff.1 hq).2
        have : x + y = -(z - x) + -(-z - y) := by abel
        rw [this]
        exact Submodule.add_mem_sup (L.neg_mem h1) (L'.neg_mem h2)
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨(Submodule.Quotient.mk x, Submodule.Quotient.mk 0), by rw [hs, add_zero]⟩
  · intro J g l
    have a1 := M.finrank_range_add_finrank_ker
    have a2 := N.finrank_range_add_finrank_ker
    have a3 := (M.prod N).finrank_range_add_finrank_ker
    rw [LinearMap.ker_prod] at a3
    have b1 := finrank_quot' (inf_le_left : LinearMap.ker M ⊓ LinearMap.ker N ≤ LinearMap.ker M)
    have b2 := finrank_quot' (inf_le_right : LinearMap.ker M ⊓ LinearMap.ker N ≤ LinearMap.ker N)
    refine ⟨?_, ?_, ?_⟩
    · show (_ : ℤ) - _ = _
      rw [b1]; omega
    · show (_ : ℤ) - _ = _
      rw [b2]; omega
    · show _ = ((_ : ℤ) - _) - ((_ : ℤ) - _)
      ring

theorem proof_5_1_2 : claim_5_1_2 := proof_9_4

/-! ### Histories -/

variable {n : ℕ}

theorem mk_eq_iff (C U : Submodule (ZMod 2) (Wd n)) (x y : C) :
    (Submodule.Quotient.mk x : Cosets C U) = Submodule.Quotient.mk y ↔ x.1 + y.1 ∈ U := by
  have h : ∀ a b : ZMod 2, a - b = a + b := by decide
  have h' : x.1 - y.1 = x.1 + y.1 := funext fun i => h _ _
  rw [Submodule.Quotient.eq, ← h']; rfl

open Classical in
theorem pinch_apply (C U : Submodule (ZMod 2) (Wd n)) (γ : Cosets C U) (X : Matrix C C ℂ)
    (x y : C) : pinch C U γ X x y =
      if Submodule.Quotient.mk x = γ ∧ Submodule.Quotient.mk y = γ then X x y else 0 := by
  show Matrix.of _ x y = _
  rw [Matrix.of_apply]

open Classical in
theorem hist_apply (C : Submodule (ZMod 2) (Wd n)) : ∀ (t : ℕ)
    (U : Fin t → Submodule (ZMod 2) (Wd n)) (γ : ∀ j, Cosets C (U j)) (X : Matrix C C ℂ) (x y : C),
    hist C U γ X x y = if (∀ j, Submodule.Quotient.mk x = γ j) ∧ ∀ j, Submodule.Quotient.mk y = γ j
      then X x y else 0 := by
  intro t
  induction t with
  | zero =>
    intro U γ X x y
    rw [if_pos ⟨fun j => j.elim0, fun j => j.elim0⟩]
    simp [hist]
  | succ t ih =>
    intro U γ X x y
    have h : hist C U γ X = pinch C (U 0) (γ 0) (hist C (fun j => U j.succ) (fun j => γ j.succ) X) := by
      simp only [hist, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    rw [h, pinch_apply, ih, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    tauto

theorem cRank_eq {E F G : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G] (M : E →ₗ[ℂ] F) (N : E →ₗ[ℂ] G)
    (h : ∀ x, M x = 0 ↔ N x = 0) : cRank M = cRank N := by
  have h1 := M.finrank_range_add_finrank_ker
  have h2 := N.finrank_range_add_finrank_ker
  have h3 : LinearMap.ker M = LinearMap.ker N := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, h]
  rw [h3] at h1
  unfold cRank
  omega

theorem proof_5_3 : claim_5_3 := by
  classical
  intro n t C U k V
  have h1 : ∀ x y : C, (∀ j, (Submodule.Quotient.mk x : Cosets C (U j)) = Submodule.Quotient.mk y) ↔
      (Submodule.Quotient.mk x : Cosets C V) = Submodule.Quotient.mk y := by
    intro x y
    simp only [mk_eq_iff]
    exact (Submodule.mem_iInf U).symm
  have h2 : ∀ x : C, hist C U (fun j => Submodule.Quotient.mk x) =
      pinch C V (Submodule.Quotient.mk x) := by
    intro x
    refine LinearMap.ext fun X => ?_
    ext a b
    rw [hist_apply, pinch_apply]
    exact if_congr (by rw [h1, h1]) rfl rfl
  have h3 : ∀ γ, (¬ ∃ x : C, ∀ j, Submodule.Quotient.mk x = γ j) → hist C U γ = 0 := by
    intro γ h
    refine LinearMap.ext fun X => ?_
    ext a b
    rw [hist_apply, if_neg fun h' => h ⟨a, h'.1⟩]; rfl
  refine ⟨h1, h2, h3, ?_⟩
  intro MH
  have hk : ∀ X, MH X = 0 ↔ MkU C V k X = 0 := by
    intro X
    rw [MkU_zero_iff]
    constructor
    · intro h γ
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
      rw [← h2]
      exact congrFun h _
    · intro h
      funext γ
      show Mk C k (hist C U γ X) = 0
      by_cases hx : ∃ x : C, ∀ j, Submodule.Quotient.mk x = γ j
      · obtain ⟨x, hx⟩ := hx
        have : γ = fun j => Submodule.Quotient.mk x := funext fun j => (hx j).symm
        rw [this, h2]; exact h _
      · rw [h3 γ hx]; exact map_zero _
  refine ⟨cRank_eq _ _ hk, cRank_eq _ _ fun X => ?_⟩
  rw [LinearMap.prod_apply, LinearMap.prod_apply]
  show (Mk C k X, MH X) = 0 ↔ (Mk C k X, MkU C V k X) = 0
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero, hk]

/-! ### Examples -/

theorem chi_repC (a : Wd 2) : chi repC a = chi repC ![a 0 + a 1, 0] := by
  ext x
  rw [chi_apply, chi_apply]
  have hx : x.1 0 = x.1 1 := x.2
  simp only [Fin.sum_univ_two, hx, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
    add_mul]

theorem nChar_repC (k : ℕ) (b : Wd 2) (h : jointWt ![0, 0] b ≤ k) (h' : jointWt ![1, 0] b ≤ k) :
    nChar repC k b = 2 := by
  have hne : chi repC ![0, 0] ≠ chi repC ![1, 0] := by
    intro h
    have h1 := DFunLike.congr_fun h (⟨![1, 1], rfl⟩ : repC)
    rw [chi_apply, chi_apply] at h1
    simp [Fin.sum_univ_two, sg, ZMod.val_one] at h1
    norm_num at h1
  have : goodChars repC k b = {chi repC ![0, 0], chi repC ![1, 0]} := by
    rw [goodChars_eq]
    apply Set.Subset.antisymm
    · rintro _ ⟨a, -, rfl⟩
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (a 0 + a 1) with h | h
      · left; rw [chi_repC a, h]
      · right; rw [Set.mem_singleton_iff, chi_repC a, h]
    · rintro _ (rfl | rfl)
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h', rfl⟩
  rw [nChar, this, Set.ncard_pair hne]

theorem nChar_bot (k : ℕ) : nChar (⊥ : Submodule (ZMod 2) (Wd 2)) k 0 = 1 := by
  have : goodChars (⊥ : Submodule (ZMod 2) (Wd 2)) k 0 = {chi ⊥ 0} := by
    rw [goodChars_eq]
    apply Set.Subset.antisymm
    · rintro _ ⟨a, -, rfl⟩
      rw [Set.mem_singleton_iff]
      ext x
      have hx : x.1 = 0 := (Submodule.mem_bot _).1 x.2
      rw [chi_apply, chi_apply, hx]; simp
    · rintro _ rfl
      refine ⟨0, ?_, rfl⟩
      have : jointWt (0 : Wd 2) 0 = 0 := by decide
      show jointWt (0 : Wd 2) 0 ≤ k
      omega
  rw [nChar, this, Set.ncard_singleton]

theorem card_rep : Nat.card (Cosets repC ⊥) = 2 := by
  let f : repC →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj 0).comp (Submodule.subtype _)
  have hf : Function.Surjective f := fun c => ⟨⟨![c, c], rfl⟩, rfl⟩
  have hk : LinearMap.ker f = (⊥ : Submodule (ZMod 2) (Wd 2)).submoduleOf repC := by
    ext x
    have hx : x.1 0 = x.1 1 := x.2
    constructor
    · intro h
      have h0 : x.1 0 = 0 := h
      show x.1 ∈ (⊥ : Submodule (ZMod 2) (Wd 2))
      rw [Submodule.mem_bot]
      funext i; fin_cases i
      · exact h0
      · exact hx.symm.trans h0
    · intro h
      have h0 : x.1 = 0 := (Submodule.mem_bot _).1 h
      show x.1 0 = 0
      rw [h0]; rfl
  have e := Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
  rw [hk, Nat.card_zmod] at e
  exact e

theorem proof_5_examples : claim_5_examples := by
  have s1 : (repC : Set (Wd 2)) = ({![0, 0], ![1, 1]} : Finset (Wd 2)) := by
    ext x
    have : ∀ x : Wd 2, x 0 = x 1 ↔ x ∈ ({![0, 0], ![1, 1]} : Finset (Wd 2)) := by decide
    exact (this x).trans Finset.mem_coe.symm
  have s2 : ((⊥ : Submodule (ZMod 2) (Wd 2)) : Set (Wd 2)) = ({0} : Finset (Wd 2)) := by
    ext x; simp
  have hM : ∀ k, cRank (Mk repC k) = nChar repC k ![0, 0] + nChar repC k ![1, 1] := by
    intro k
    rw [(proof_9_4 2 repC ⊥ k bot_le).1, s1, finsum_mem_coe_finset,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  have hU : ∀ k, cRank (MkU repC ⊥ k) = 2 := by
    intro k
    rw [(proof_9_4 2 repC ⊥ k bot_le).2.1, s2, finsum_mem_coe_finset, Finset.sum_singleton,
      nChar_bot, card_rep]
  have e0 : (![0, 0] : Wd 2) = 0 := by decide
  have e1 : (![1, 1] : Wd 2) ≠ 0 := by decide
  have h11 : nChar repC 1 ![1, 1] = 0 := by
    have : goodChars repC 1 ![1, 1] = ∅ := by
      rw [goodChars_eq, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
      have : ∀ a : Wd 2, ¬ jointWt a ![1, 1] ≤ 1 := by decide
      exact this
    rw [nChar, this, Set.ncard_empty]
  refine ⟨?_, ⟨?_, hU 0⟩, ⟨?_, hU 1⟩, ⟨?_, hU 2⟩, proof_9_5, proof_9_6⟩
  · ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hx : x 0 = x 1 := hx
      refine ⟨x 0, ?_⟩
      funext i; fin_cases i <;> simp [hx]
    · rintro ⟨c, rfl⟩
      show (c • ![1, 1] : Wd 2) 0 = (c • ![1, 1] : Wd 2) 1
      simp
  · rw [hM, e0, (nChar_zero repC).1, (nChar_zero repC).2 _ e1]
  · rw [hM, nChar_repC 1 _ (by decide) (by decide), h11]
  · rw [hM, nChar_repC 2 _ (by decide) (by decide), nChar_repC 2 _ (by decide) (by decide)]

/-! ### Positive perturbations -/

section Pert
variable {D : Type} [Fintype D] [DecidableEq D]

/-- The real quadratic form of a matrix. -/
noncomputable def qf (X : Matrix D D ℂ) (v : D → ℂ) : ℝ := (star v ⬝ᵥ X *ᵥ v).re

theorem qf_cont (X : Matrix D D ℂ) : Continuous (qf X) := by
  unfold qf
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  fun_prop

theorem qf_smul (X : Matrix D D ℂ) (r : ℝ) (v : D → ℂ) : qf X ((r : ℂ) • v) = r ^ 2 * qf X v := by
  unfold qf
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have : ((r : ℂ) * star (r : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [this, Complex.re_ofReal_mul]

theorem pert [Nonempty D] {ρ X : Matrix D D ℂ} (hρ : ρ.PosDef) (hX : X.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (ρ + (ε : ℂ) • X).PosSemidef := by
  classical
  let S : Set (D → ℂ) := {v | ∑ i, ‖v i‖ ^ 2 = 1}
  have hcl : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hb : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : D → ℂ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : ‖v i‖ ^ 2 ≤ 1 := by
      have hv : ∑ i, ‖v i‖ ^ 2 = 1 := hv
      rw [← hv]
      exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (v i)]
  have hK : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hb
  have hne : S.Nonempty := by
    obtain ⟨d⟩ := ‹Nonempty D›
    refine ⟨Pi.single d 1, ?_⟩
    show ∑ i, ‖(Pi.single d (1:ℂ) : D → ℂ) i‖ ^ 2 = 1
    rw [Finset.sum_eq_single d]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne (qf_cont ρ).continuousOn
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn hne (qf_cont X).abs.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    have : ∑ i : D, ‖(0 : D → ℂ) i‖ ^ 2 = 1 := hu
    simp at this
  have hc : 0 < qf ρ u := (Complex.pos_iff.1 (hρ.dotProduct_mulVec_pos hu0)).1
  set c := qf ρ u
  set B := |qf X w|
  have hB : 0 ≤ B := abs_nonneg _
  refine ⟨c / (B + 1), div_pos hc (by linarith), ?_⟩
  have hH : (ρ + ((c / (B + 1) : ℝ) : ℂ) • X).IsHermitian := by
    refine hρ.isHermitian.add ?_
    show ((((c / (B + 1) : ℝ) : ℂ)) • X)ᴴ = _
    rw [Matrix.conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have him : (star v ⬝ᵥ (ρ + ((c / (B + 1) : ℝ) : ℂ) • X) *ᵥ v).im = 0 := by
    have h : star (star v ⬝ᵥ (ρ + ((c / (B + 1) : ℝ) : ℂ) • X) *ᵥ v) =
        star v ⬝ᵥ (ρ + ((c / (B + 1) : ℝ) : ℂ) • X) *ᵥ v := by
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH.eq,
        ← Matrix.dotProduct_mulVec]
    exact Complex.conj_eq_iff_im.1 h
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  have hsplit : (star v ⬝ᵥ (ρ + ((c / (B + 1) : ℝ) : ℂ) • X) *ᵥ v).re =
      qf ρ v + c / (B + 1) * qf X v := by
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Complex.re_ofReal_mul]; rfl
  rw [hsplit]
  by_cases hv : v = 0
  · subst hv; simp [qf]
  set r := Real.sqrt (∑ i, ‖v i‖ ^ 2)
  have hs : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
      pow_pos (norm_pos_iff.2 hi) 2⟩
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt hs.le
  let z : D → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  have hz : z ∈ S := by
    show ∑ i, ‖((r⁻¹ : ℝ) : ℂ) * v i‖ ^ 2 = 1
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_pos hr 2).ne']
  have hv' : v = (r : ℂ) • z := by
    show v = (r : ℂ) • ((r⁻¹ : ℝ) : ℂ) • v
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hv', qf_smul, qf_smul]
  have h1 : c ≤ qf ρ z := hmin hz
  have h2 : |qf X z| ≤ B := hmax hz
  have h3 : c / (B + 1) * |qf X z| ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h4 : -(c / (B + 1) * |qf X z|) ≤ c / (B + 1) * qf X z := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_abs_le _) (div_pos hc (by linarith)).le
  have : r ^ 2 * qf ρ z + c / (B + 1) * (r ^ 2 * qf X z) =
      r ^ 2 * (qf ρ z + c / (B + 1) * qf X z) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (by linarith)

end Pert

/-! ### Current recovery -/

open Classical in
theorem marg_empty (C : Submodule (ZMod 2) (Wd n)) (X : Matrix C C ℂ) (u v : (∅ : Finset (Fin n)) → ZMod 2) :
    codeMarg C ∅ X u v = X.trace := by
  rw [codeMarg_apply]
  show _ = ∑ x, X x x
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · refine if_pos ⟨fun i => absurd i.2 (Finset.notMem_empty _),
      fun i => absurd i.2 (Finset.notMem_empty _), fun _ _ => rfl⟩
  · intro y _ hy
    refine if_neg fun h => hy ?_
    exact Subtype.ext (funext fun i => (h.2.2 i (Finset.notMem_empty _)).symm)
  · simp

open Classical in
theorem marg_univ (C : Submodule (ZMod 2) (Wd n)) (X : Matrix C C ℂ) (x y : C) :
    codeMarg C Finset.univ X (fun i => x.1 i) (fun i => y.1 i) = X x y := by
  rw [codeMarg_apply, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · exact if_pos ⟨fun _ => rfl, fun _ => rfl, fun i hi => absurd (Finset.mem_univ i) hi⟩
  · intro b _ hb
    exact if_neg fun h => hb (Subtype.ext (funext fun i => h.2.1 ⟨i, Finset.mem_univ i⟩))
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ =>
      if_neg fun h => ha (Subtype.ext (funext fun i => h.1 ⟨i, Finset.mem_univ i⟩))
  · simp

open Classical in
theorem trace_of_ker (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ)
    (h : MkU C U k X = 0) : X.trace = 0 := by
  letI : Fintype (Cosets C U) := Fintype.ofFinite _
  have h1 : ∀ γ, (pinch C U γ X).trace = 0 := fun γ => by
    have := (Mk_zero_iff C k _).1 ((MkU_zero_iff C U k X).1 h γ) ∅ (by simp)
    rw [← marg_empty C _ (fun _ => 0) (fun _ => 0), this]; rfl
  have h2 : X.trace = ∑ γ, (pinch C U γ X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (Submodule.Quotient.mk x : Cosets C U)]
    · rw [pinch_apply, if_pos ⟨rfl, rfl⟩]
    · intro γ _ hγ
      rw [pinch_apply, if_neg fun h => hγ h.1.symm]
    · simp
  rw [h2]; exact Finset.sum_eq_zero fun γ _ => h1 γ

/-- Operators with no entries inside a coset are invisible at every order. -/
theorem cross_ker (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (X : Matrix C C ℂ)
    (h : ∀ x y : C, x.1 + y.1 ∈ U → X x y = 0) : MkU C U k X = 0 := by
  classical
  rw [MkU_zero_iff]
  intro γ
  have : pinch C U γ X = 0 := by
    ext x y
    rw [pinch_apply]
    split_ifs with h'
    · exact h x y ((mk_eq_iff C U x y).1 (h'.1.trans h'.2.symm))
    · rfl
  rw [this, map_zero]

theorem ker_full (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (hk : n ≤ k) (X : Matrix C C ℂ)
    (h : MkU C U k X = 0) (x y : C) (hxy : x.1 + y.1 ∈ U) : X x y = 0 := by
  classical
  have h1 := (Mk_zero_iff C k _).1 ((MkU_zero_iff C U k X).1 h (Submodule.Quotient.mk y))
    Finset.univ (by simpa using hk)
  have h2 := marg_univ C (pinch C U (Submodule.Quotient.mk y) X) x y
  rw [h1, pinch_apply, if_pos ⟨(mk_eq_iff C U x y).2 hxy, rfl⟩] at h2
  exact h2.symm

/-- Antisymmetric edge functions supported on the Hamiltonian edges that cross cosets. -/
def crossFn (C U : Submodule (ZMod 2) (Wd n)) (H : Matrix C C ℂ) : Submodule ℝ (C → C → ℝ) where
  carrier := {g | (∀ x y, g x y = -g y x) ∧ ∀ x y, ¬ (H x y ≠ 0 ∧ x.1 + y.1 ∉ U) → g x y = 0}
  add_mem' {f g} h1 h2 := by
    refine ⟨fun x y => ?_, fun x y h => ?_⟩
    · show f x y + g x y = -(f y x + g y x)
      rw [h1.1 x y, h2.1 x y]; ring
    · show f x y + g x y = 0
      rw [h1.2 x y h, h2.2 x y h, add_zero]
  zero_mem' := ⟨fun x y => by simp, fun x y _ => rfl⟩
  smul_mem' r g h := by
    refine ⟨fun x y => ?_, fun x y h' => ?_⟩
    · show r * g x y = -(r * g y x)
      rw [h.1 x y]; ring
    · show r * g x y = 0
      rw [h.2 x y h', mul_zero]

theorem herm_entry {D : Type} (X : Herm D) (x y : D) : X.1 x y = star (X.1 y x) := by
  have h : star X.1 = X.1 := X.2
  conv_lhs => rw [← h]
  rfl

theorem crossFn_le (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) {ħ : ℝ} (hħ : 0 < ħ)
    {H : Matrix C C ℂ} (hH : H.IsHermitian) :
    crossFn C U H ≤ (LinearMap.ker (hermPart (MkU C U k))).map (currOf ħ H) := by
  intro g hg
  have hHe : ∀ x y, H x y = star (H y x) := fun x y => (hH.apply x y).symm
  let X : Matrix C C ℂ := Matrix.of fun a b =>
    ((ħ / 2 * g b a / Complex.normSq (H a b) : ℝ) : ℂ) * (Complex.I * H a b)
  have hX : ∀ a b, X a b = ((ħ / 2 * g b a / Complex.normSq (H a b) : ℝ) : ℂ) *
    (Complex.I * H a b) := fun a b => by show Matrix.of _ a b = _; rw [Matrix.of_apply]
  have hXs : star X = X := by
    ext a b
    show star (X b a) = X a b
    rw [hX, hX, hHe b a, hg.1 a b]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.normSq_conj, Complex.conj_conj]
    push_cast; ring
  have hcomm : ∀ x y : C, x.1 + y.1 = y.1 + x.1 := fun x y => add_comm _ _
  refine ⟨⟨X, hXs⟩, ?_, ?_⟩
  · refine LinearMap.mem_ker.2 (cross_ker C U k X fun x y h => ?_)
    rw [hX, hg.2 y x fun h' => h'.2 (by rw [hcomm]; exact h)]
    simp
  · funext x y
    show 2 / ħ * (H x y * X y x).im = g x y
    by_cases h : H x y = 0
    · rw [h, zero_mul, Complex.zero_im, mul_zero, hg.2 x y fun h' => h'.1 h]
    · have h1 : Complex.normSq (H y x) ≠ 0 := by
        rw [hHe y x, Complex.star_def, Complex.normSq_conj]
        exact (Complex.normSq_pos.2 h).ne'
      have h2 : H x y * X y x =
          ((ħ / 2 * g x y / Complex.normSq (H y x) * Complex.normSq (H y x) : ℝ) : ℂ) *
            Complex.I := by
        rw [hX, hHe x y]
        have := Complex.normSq_eq_conj_mul_self (z := H y x)
        rw [Complex.ofReal_mul (_ / _), this, Complex.star_def]; ring
      rw [h2, div_mul_cancel₀ _ h1, Complex.im_ofReal_mul, Complex.I_im]
      field_simp

theorem map_full (C U : Submodule (ZMod 2) (Wd n)) (k : ℕ) (hk : n ≤ k) {ħ : ℝ} (hħ : 0 < ħ)
    {H : Matrix C C ℂ} (hH : H.IsHermitian) :
    (LinearMap.ker (hermPart (MkU C U k))).map (currOf ħ H) = crossFn C U H := by
  refine le_antisymm ?_ (crossFn_le C U k hħ hH)
  rintro _ ⟨X, hX, rfl⟩
  have hX' : MkU C U k X.1 = 0 := hX
  refine ⟨fun x y => ?_, fun x y h => ?_⟩
  · show 2 / ħ * (H x y * X.1 y x).im = -(2 / ħ * (H y x * X.1 x y).im)
    have : H y x * X.1 x y = star (H x y * X.1 y x) := by
      rw [star_mul', ← herm_entry X x y, hH.apply y x]
    rw [this, Complex.star_def, Complex.conj_im]; ring
  · show 2 / ħ * (H x y * X.1 y x).im = 0
    by_cases h1 : H x y = 0
    · rw [h1]; simp
    · have h2 : x.1 + y.1 ∈ U := by
        by_contra h3; exact h ⟨h1, h3⟩
      rw [ker_full C U k hk X.1 hX' y x (by rw [add_comm]; exact h2)]; simp

theorem self_add (x : Wd n) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact funext fun i => h _

open Classical in
theorem finrank_cross (C U : Submodule (ZMod 2) (Wd n)) {H : Matrix C C ℂ} (hH : H.IsHermitian) :
    2 * Module.finrank ℝ (crossFn C U H) =
      {p : C × C | H p.1 p.2 ≠ 0 ∧ p.1.1 + p.2.1 ∉ U}.ncard := by
  let ord := Fintype.equivFin C
  let E : Finset (C × C) := Finset.univ.filter fun p => H p.1 p.2 ≠ 0 ∧ p.1.1 + p.2.1 ∉ U
  let E₁ := E.filter fun p => ord p.1 < ord p.2
  let E₂ := E.filter fun p => ¬ ord p.1 < ord p.2
  have hsym : ∀ p : C × C, p ∈ E ↔ p.swap ∈ E := by
    intro p
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
    rw [← hH.apply p.1 p.2, star_ne_zero, add_comm]
  have hne : ∀ p ∈ E, p.1 ≠ p.2 := by
    rintro ⟨x, y⟩ h rfl
    exact (Finset.mem_filter.1 h).2.2 (by show x.1 + x.1 ∈ U; rw [self_add]; exact U.zero_mem)
  have hcard : E₁.card = E₂.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_filter.2 ⟨(hsym p).1 h1, not_lt.2 h2.le⟩
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine ⟨p.swap, Finset.mem_filter.2 ⟨(hsym p).1 h1, ?_⟩, Prod.swap_swap p⟩
      refine lt_of_le_of_ne (not_lt.1 h2) fun h => hne p h1 ?_
      exact (ord.injective h).symm
  have hE : {p : C × C | H p.1 p.2 ≠ 0 ∧ p.1.1 + p.2.1 ∉ U}.ncard = E₁.card + E₂.card := by
    rw [Finset.card_filter_add_card_filter_not, ← Set.ncard_coe_finset]
    congr 1; ext p; simp [E]
  let r : crossFn C U H →ₗ[ℝ] (E₁ → ℝ) :=
    { toFun := fun g p => g.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Bijective r := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      refine Subtype.ext (funext fun x => funext fun y => ?_)
      show g.1 x y = 0
      have hz : ∀ p ∈ E₁, g.1 p.1 p.2 = 0 := fun p hp => congrFun hg ⟨p, hp⟩
      by_cases h : (x, y) ∈ E
      · by_cases h' : ord x < ord y
        · exact hz (x, y) (Finset.mem_filter.2 ⟨h, h'⟩)
        · have h2 : (y, x) ∈ E₁ := by
            refine Finset.mem_filter.2 ⟨(hsym (x, y)).1 h, ?_⟩
            exact lt_of_le_of_ne (not_lt.1 h') fun e => hne _ h (ord.injective e).symm
          rw [g.2.1, hz _ h2, neg_zero]
      · refine g.2.2 x y fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    · intro f
      let g : C → C → ℝ := fun x y =>
        (if h : (x, y) ∈ E₁ then f ⟨_, h⟩ else 0) - (if h : (y, x) ∈ E₁ then f ⟨_, h⟩ else 0)
      have hg : g ∈ crossFn C U H := by
        refine ⟨fun x y => ?_, fun x y h => ?_⟩
        · show (_ - _ : ℝ) = -(_ - _); ring
        · have h1 : (x, y) ∉ E := fun h' => h (Finset.mem_filter.1 h').2
          have h2 : (y, x) ∉ E := fun h' => h1 ((hsym (x, y)).2 h')
          show (_ - _ : ℝ) = 0
          rw [dif_neg fun h' => h1 (Finset.mem_filter.1 h').1,
            dif_neg fun h' => h2 (Finset.mem_filter.1 h').1, sub_zero]
      refine ⟨⟨g, hg⟩, ?_⟩
      funext p
      show (_ - _ : ℝ) = _
      rw [dif_pos p.2, dif_neg, sub_zero]
      intro h'
      exact lt_asymm (Finset.mem_filter.1 p.2).2 (Finset.mem_filter.1 h').2
  rw [(LinearEquiv.ofBijective r hr).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, hE, ← hcard, two_mul]

theorem proof_5_4 : claim_5_4 := by
  classical
  intro n C U k ħ H hħ hH M J A
  have hdet : (∀ X Y, M X = M Y → J X = J Y) ↔ A = ⊥ := by
    constructor
    · intro h
      rw [eq_bot_iff]
      rintro _ ⟨X, hX, rfl⟩
      have h1 : M X = M 0 := by rw [map_zero]; exact hX
      have := h X 0 h1
      rw [map_zero] at this
      exact this
    · intro h X Y hXY
      have h1 : J (X - Y) ∈ A := ⟨X - Y, by
        show M (X - Y) = 0
        rw [map_sub, hXY, sub_self], rfl⟩
      rw [h, Submodule.mem_bot, map_sub, sub_eq_zero] at h1
      exact h1
  have hcross : (∃ x y : C, H x y ≠ 0 ∧ x.1 + y.1 ∉ U) → A ≠ ⊥ := by
    rintro ⟨x, y, h⟩ hA
    have h0 : crossFn C U H = ⊥ := le_bot_iff.1 ((crossFn_le C U k hħ hH).trans hA.le)
    have h1 := finrank_cross C U hH
    rw [h0, finrank_bot, mul_zero] at h1
    have h2 := (Set.ncard_eq_zero (Set.toFinite _)).1 h1.symm
    exact (Set.eq_empty_iff_forall_notMem.1 h2 (x, y)) h
  refine ⟨?_, hdet, fun ρ hρ htr => ⟨fun h => ?_, fun h σ _ _ hσ => hdet.2 h σ ρ hσ⟩, hcross,
    fun hk => ⟨⟨fun h x y _ hxy => ?_, fun h => ?_⟩, ?_⟩⟩
  · have a1 := (M.prod J).finrank_range_add_finrank_ker
    have a2 := M.finrank_range_add_finrank_ker
    have a3 := (J.domRestrict (LinearMap.ker M)).finrank_range_add_finrank_ker
    have e1 : LinearMap.range (J.domRestrict (LinearMap.ker M)) = A := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have e2 : Module.finrank ℝ (LinearMap.ker (J.domRestrict (LinearMap.ker M))) =
        Module.finrank ℝ (LinearMap.ker (M.prod J)) := by
      rw [LinearMap.ker_prod]
      have : LinearMap.ker (J.domRestrict (LinearMap.ker M)) =
          (LinearMap.ker M ⊓ LinearMap.ker J).submoduleOf (LinearMap.ker M) := by
        ext x
        constructor
        · intro hx; exact ⟨x.2, hx⟩
        · intro hx; exact hx.2
      rw [this]
      exact (Submodule.submoduleOfEquivOfLe inf_le_left).finrank_eq
    rw [e1, e2] at a3
    omega
  · rw [eq_bot_iff]
    rintro _ ⟨X, hX, rfl⟩
    have hX' : MkU C U k X.1 = 0 := hX
    have hXh : X.1.IsHermitian := X.2
    obtain ⟨ε, hε, hp⟩ := pert hρ hXh
    have hval : (ρ + ε • X).1 = ρ.1 + (ε : ℂ) • X.1 := by
      show ρ.1 + ε • X.1 = _
      congr 1
      ext a b
      show ε • X.1 a b = (ε : ℂ) * X.1 a b
      rw [Complex.real_smul]
    have h1 := h (ρ + ε • X) (by rw [hval]; exact hp) (by
      rw [hval, Matrix.trace_add, Matrix.trace_smul, trace_of_ker C U k X.1 hX', smul_zero,
        add_zero, htr]) (by
      have : M X = 0 := hX
      rw [map_add, map_smul, this, smul_zero, add_zero])
    rw [map_add, map_smul, add_eq_left, smul_eq_zero] at h1
    exact h1.resolve_left hε.ne'
  · by_contra hU
    exact hcross ⟨x, y, hxy, hU⟩ h
  · show A = ⊥
    have hA : A = crossFn C U H := map_full C U k hk hħ hH
    rw [hA, eq_bot_iff]
    intro g hg
    rw [Submodule.mem_bot]
    funext x y
    refine hg.2 x y fun h' => h'.2 ?_
    refine h x y ?_ h'.1
    rintro rfl
    exact h'.2 (by rw [self_add]; exact U.zero_mem)
  · have hA : A = crossFn C U H := map_full C U k hk hħ hH
    rw [hA]; exact finrank_cross C U hH

end Nightfall.Monograph
